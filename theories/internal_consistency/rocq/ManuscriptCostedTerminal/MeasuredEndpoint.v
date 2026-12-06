(** The stopped contradiction uses one concrete cost table and observer for
    the whole certificate. Its remaining beta input bounds the semantic
    cost of the reconstructed witness in both directions by eight squares. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticQuantifierBlocks
 ArithmeticClauseFormula ArithmeticLocalAssignments ArithmeticOrderDeductions ArithmeticBoundedBlockSubstitution ArithmeticDigitSubstitution ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution ArithmeticGroundHornSyntax ArithmeticDomainSyntax.
From ManuscriptObservationCost Require CostProgram.
From ManuscriptArithmeticTerminal Require Import FreshTest SortObservation.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews HeadFacts GradeInduction StoppedHead.
From ManuscriptArithmeticTransport Require Import ObservationGrid.
From ManuscriptArithmeticTransport Require FreshContradiction TraceActions.
From ManuscriptCostedTerminal Require Import MarkerCost MeasuredTable.
From ManuscriptCostedTerminal Require MeasuredStep CostRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation one:=(Succ Zero).
Definition params X O U K i:=nth i [X;O;U;K] Zero.
Lemma stopped_absurd G a W V R H M c t (md:derives G(TypingProgram.model V R(Succ W)H))
 (B:derives G(background a W R V))(space:derives G(Le FreshContradiction.query V))
 (rebuild:derives G(MeasuredStep.service a V H M))(T:derives G(typed V H one probe_types probe_grades c t var0 Zero))
 (N:derives G(stopped V H t))(cap:derives G(Le c M)):derives G Bot.
Proof.
 eapply ex_elim;[exact(allocate G a W R V M B)|].
 match goal with |-derives (?A::?C) _=>pose proof(and_right _ _ _ (here C A)) as law end.
 pose proof(and_right _ _ _ law) as flags;pose proof(and_right _ _ _ flags) as ends.
 pose proof(renaming _ _ S md) as m;rewrite TypingViews.model_ren in m.
 pose proof(renaming _ _ S B) as b;rewrite background_ren in b.
 pose proof(renaming _ _ S rebuild) as svc;rewrite MeasuredStep.service_ren in svc.
 pose proof(renaming _ _ S T) as ty;unfold typed in ty;rewrite fact_rename in ty.
 pose proof(renaming _ _ S N) as n;rewrite stop_ren in n.
 eapply FreshContradiction.exclude;[apply under;exact m|apply under;exact(and_left _ _ _ b)|
 apply under;exact(and_left _ _ _ (and_right _ _ _ b))|apply under;exact(renaming _ _ S space)|
 exact(and_left _ _ _ flags)|exact(and_left _ _ _ ends)|eapply MeasuredStep.steps;[apply under;exact m|exact(and_left _ _ _ law)|apply under;exact svc]|
 exact(and_right _ _ _ ends)|apply under;exact ty|apply under;exact n|apply under;exact(renaming _ _ S cap)].
Qed.
Definition for_models W R V H M X U:=ArithmeticQuantifierBlocks.alls 2
 (Imp(ObservationProgram.model (up 2 X)(up 2 R)(Succ(up 2 W))(Var 1))
 (Imp(CostProgram.model(up 2 U)(Var 0))(MeasuredStep.service (params (up 2 X)(Var 1)(up 2 U)(Var 0))
 (up 2 V)(up 2 H)(up 2 M)))).
Lemma service_ext a b V H M (E:forall i,a i=b i):MeasuredStep.service a V H M=MeasuredStep.service b V H M.
Proof. unfold MeasuredStep.service,MeasuredStep.request,MeasuredStep.edge,MeasuredStep.output,MeasuredStages.pair_rows,map_terms;rewrite !E;reflexivity. Qed.
Lemma for_models_ren W R V H M X U f:rename_formula f(for_models W R V H M X U)=
 for_models(rn f W)(rn f R)(rn f V)(rn f H)(rn f M)(rn f X)(rn f U).
Proof.
 unfold for_models;cbn[ArithmeticQuantifierBlocks.alls rename_formula];rewrite ArgumentSelection.model_rename,CostProgram.model_ren,MeasuredStep.service_ren.
 cbn[rn];unfold up;rewrite !ArithmeticEquality.ArithmeticEquality.rename_term_comp;do 4 f_equal;apply service_ext.
 intros [|[|[|[|i]]]];cbn[params nth map_terms rn lift_rename];rewrite ?ArithmeticEquality.ArithmeticEquality.rename_term_comp;try destruct i;reflexivity.
Qed.
Lemma svc_sub a V H M s:subst_formula s(MeasuredStep.service a V H M)=
 MeasuredStep.service(map_terms(subst_term s)a)(subst_term s V)(subst_term s H)(subst_term s M).
Proof.
 unfold MeasuredStep.service;cbn[ArithmeticQuantifierBlocks.alls subst_formula];rewrite MeasuredStep.request_sub.
 repeat (lazymatch goal with |- context[subst_term ?z (up 7 ?t)] =>
   change (subst_term z (up 7 t)) with (subst_term (ArithmeticGroundHornSyntax.lifts 7 s)(up 7 t));rewrite ArithmeticGroundHornSyntax.lifted_up end).
 unfold MeasuredStep.request,MeasuredStep.edge,MeasuredStep.output,MeasuredStages.pair_rows,map_terms.
 repeat (lazymatch goal with |- context[subst_term ?z (up 7 ?t)] =>
   change (subst_term z (up 7 t)) with (subst_term (ArithmeticGroundHornSyntax.lifts 7 s)(up 7 t));rewrite ArithmeticGroundHornSyntax.lifted_up end);reflexivity.
Qed.
Lemma applied G W R V H M X U O K (P:derives G(for_models W R V H M X U))
 (om:derives G(ObservationProgram.model X R(Succ W)O))(km:derives G(CostProgram.model U K)):
 derives G(MeasuredStep.service(params X O U K)V H M).
Proof.
 pose(v:=fun i=>nth i [K;O] Zero).
 pose proof(TraceActions.all_assigned 2 _ _ v P) as z;cbn[subst_formula] in z;rewrite svc_sub in z.
 unfold ObservationProgram.model,CostProgram.model in z;rewrite !ArithmeticLeastModelSubstitution.least_subst,
   !ArithmeticHornModelSubstitution.relative_operator_subst in z.
 cbn[subst_term] in z;repeat rewrite ArithmeticDigitSubstitution.lift_shift in z;repeat rewrite ArithmeticLocalAssignments.assign_up in z.
 pose proof(imp_elim _ _ _ (imp_elim _ _ _ z om) km) as result.
 rewrite (service_ext _ (params X O U K)) in result;[exact result|].
 intros [|[|[|[|i]]]];cbn [params nth map_terms subst_term];repeat rewrite ArithmeticLocalAssignments.assign_up;try destruct i;reflexivity.
Qed.
Lemma open_models G X U R W (use:forall J f O K,(forall A,derives G A->derives J(rename_formula f A))->
 derives J(ObservationProgram.model(rn f X)(rn f R)(Succ(rn f W))O)->derives J(CostProgram.model(rn f U)K)->derives J Bot):derives G Bot.
Proof.
 eapply ex_elim;[exact(ObservationProgram.build_table G X R(Succ W))|].
 match goal with |-derives ?J _=>pose proof (CostProgram.build J(sh U)) as c end.
 eapply ex_elim;[exact c|].
 eapply (use _ (fun i=>S(S i)) (Var 1)(Var 0)).
 - intros A P;rewrite <-(ArithmeticDomainSyntax.ArithmeticDomainSyntax.rename_formula_comp A S S);apply under,renaming,under,renaming,P.
 - apply under.
   match goal with |-derives (map _ (?P::?rest)) _=>pose proof(renaming _ _ S (and_right _ _ _ (here rest P))) as p end.
   rewrite ArgumentSelection.model_rename in p;unfold sh in p;cbn [rn] in p;rewrite !ArithmeticEquality.ArithmeticEquality.rename_term_comp in p;exact p.
 - rewrite <-(ArithmeticEquality.ArithmeticEquality.rename_term_comp U S S);eapply and_right;apply here.
Qed.
Lemma fee_ren f:rn f fee=fee. Proof. reflexivity. Qed.
Local Opaque fee.
Theorem exclude G W R V H M X U c t (md:derives G(TypingProgram.model V R(Succ W)H))
 (raw:derives G(ArithmeticCheckerFacts.model W R(Succ W)))(index:derives G(fact R(Succ W) Natural[nc 0;Zero]))
 (space:derives G(Le FreshContradiction.query V))(fits:derives G(Le(needed V) X))(funds:derives G(Le fee U))
 (rebuild:derives G(for_models W R V H M X U))(T:derives G(typed V H one probe_types probe_grades c t var0 Zero))
 (N:derives G(stopped V H t))(cap:derives G(Le c M)):derives G Bot.
Proof.
 eapply (open_models G X U R W);intros J f O K mv om km.
 pose proof(mv _ md) as md0;rewrite TypingViews.model_ren in md0.
 pose proof(mv _ raw) as raw0;rewrite ArithmeticCheckerFacts.model_rename in raw0.
 pose proof(mv _ index) as idx;rewrite fact_rename in idx.
 pose proof(mv _ fits) as b;cbn[rename_formula] in b;rewrite MarkerPrice.price_ren in b.
 pose proof(mv _ funds) as c0;cbn[rename_formula] in c0;rewrite fee_ren in c0.
 pose proof(mv _ rebuild) as svc;rewrite for_models_ren in svc.
 pose proof(mv _ T) as ty;unfold typed in ty;rewrite fact_rename in ty.
 pose proof(mv _ N) as n;rewrite stop_ren in n.
 eapply (stopped_absurd J (params(rn f X) O (rn f U) K));[exact md0| |exact(mv _ space)|exact(applied _ _ _ _ _ _ _ _ _ _ svc om km)|exact ty|exact n|exact(mv _ cap)].
 unfold background,measured;repeat first[exact raw0|exact idx|exact om|exact km|exact b|
 exact(CostRows.realize (MarkerCost.row measured_probe) km c0)|apply and_intro].
Qed.
Definition sentence:=ArithmeticQuantifierBlocks.alls 9
 (Imp(TypingProgram.model(Var 6)(Var 7)(Succ(Var 8))(Var 5))
 (Imp(ArithmeticCheckerFacts.model(Var 8)(Var 7)(Succ(Var 8)))(Imp(fact(Var 7)(Succ(Var 8)) Natural[nc 0;Zero])
 (Imp(Le FreshContradiction.query(Var 6))(Imp(Le(needed(Var 6))(Var 3))(Imp(Le fee(Var 2))
 (Imp(for_models(Var 8)(Var 7)(Var 6)(Var 5)(Var 4)(Var 3)(Var 2))
 (Imp(typed(Var 6)(Var 5)one probe_types probe_grades (Var 1)(Var 0)var0 Zero)
 (Imp(stopped(Var 6)(Var 5)(Var 0))(Not(Le(Var 1)(Var 4)))))))))))).
Theorem uniform:derives [] sentence.
Proof. do 9 apply all_intro;do 10 apply imp_intro;eapply exclude;
 [do 9 apply under|do 8 apply under|do 7 apply under|do 6 apply under|do 5 apply under|do 4 apply under|
  do 3 apply under|do 2 apply under|apply under|];apply here. Qed.
Print Assumptions uniform.
