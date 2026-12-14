(** Convert a bound on the structural cost of one observed beta step into
    the finite-table action of its actual, strictly positive proof code. *)
From Stdlib Require Import List Lia.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptArithmeticTyping Require TypingViews TypingProgram.
From ManuscriptArithmeticTransport Require Import ObservationGrid EquationView.
From ManuscriptArithmeticTransport Require EqualityTransport TraceActions ObserverTable StepWitnesses.
From ManuscriptCostedTerminal Require Import MeasuredStages.
From PTSrk.FiniteObservations Require ArithmeticEnvelope.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticOrderDeductions ArithmeticPairDeductions
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticClauseFormula ArithmeticFormulaActions ArithmeticExponentLaws ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticSuccessorDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation block:=ArithmeticBoundedQuantifierBlocks.exists_block.
Local Abbreviation choose:=TraceActions.choose.
Local Abbreviation scale:=ArithmeticEnvelope.scale.
Local Abbreviation price:=ArithmeticEnvelope.price.
Definition output a t p k:=block 2 (a 2)
 (And(pair_rows(map_terms(up 2)a)(up 2 t)(Var 1)(up 2 p)(Var 0))(Le(Var 0)(price(up 2 k)))).
Definition edge a x y d p k:=Imp(pair_rows a x d p k)(output a y p k).
Definition request a V H M n e x y d p k:=Imp(fact H(Succ V) Context[n;e;x;y])
 (Imp(Le(scale k)(ceiling M))(And(edge a x y d p k)(edge a y x d p k))).
Definition service a V H M:=ArithmeticQuantifierBlocks.alls 7(request(map_terms(up 7)a)(up 7 V)(up 7 H)(up 7 M)
 (Var 6)(Var 5)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)).
Lemma out_ren a t p k f:rename_formula f(output a t p k)=output(map_terms(rn f)a)(rn f t)(rn f p)(rn f k).
Proof. unfold output;rewrite ArithmeticBoundedClauseSyntax.block_rename;cbn[rename_formula];rewrite rows_ren;unfold pair_rows,map_terms;
 change (rn _ (price(up 2 k))) with (price(rn (ArithmeticClauseRenaming.ArithmeticClauseRenaming.lift_many 2 f)(up 2 k)));
 rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma out_sub a t p k s:subst_formula s(output a t p k)=output(map_terms(st s)a)(st s t)(st s p)(st s k).
Proof. unfold output;rewrite BoundedObservation.block_sub;cbn[subst_formula];rewrite rows_sub;unfold pair_rows,map_terms;
 change (st _ (price(up 2 k))) with (price(st (ArithmeticGroundHornSyntax.lifts 2 s)(up 2 k)));
 rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma request_ren a V H M n e x y d p k f:rename_formula f(request a V H M n e x y d p k)=
 request(map_terms(rn f)a)(rn f V)(rn f H)(rn f M)(rn f n)(rn f e)(rn f x)(rn f y)(rn f d)(rn f p)(rn f k).
Proof. unfold request,edge;cbn[rename_formula];rewrite fact_rename,!rows_ren,!out_ren;reflexivity. Qed.
Lemma request_sub a V H M n e x y d p k s:subst_formula s(request a V H M n e x y d p k)=
 request(map_terms(st s)a)(st s V)(st s H)(st s M)(st s n)(st s e)(st s x)(st s y)(st s d)(st s p)(st s k).
Proof. unfold request,edge;cbn[subst_formula];rewrite fact_subst,!rows_sub,!out_sub;reflexivity. Qed.
Lemma service_ren a V H M f:rename_formula f(service a V H M)=service(map_terms(rn f)a)(rn f V)(rn f H)(rn f M).
Proof.
 unfold service;cbn[ArithmeticQuantifierBlocks.alls rename_formula];rewrite request_ren.
 unfold request,edge,output,pair_rows,map_terms,up;rewrite !rename_term_comp;reflexivity.
Qed.
Lemma move G a V H M n e x y b d p k (S:derives G(service a V H M))
 (E:derives G(fact H(Succ V) Context[n;e;x;y]))(B:derives G(Le(scale k)(ceiling M)))
 (P:derives G(pair_rows a (choose b x y)d p k)):derives G(output a (choose b y x)p k).
Proof.
 pose (v:=fun i=>nth i [k;p;d;y;x;e;n] Zero).
 pose proof(TraceActions.all_assigned 7 G _ v S) as s;rewrite request_sub in s.
 unfold request,edge,output,pair_rows,map_terms in s;rewrite !ArithmeticLocalAssignments.assign_up in s.
 pose proof(imp_elim _ _ _ (imp_elim _ _ _ s E) B) as pair;destruct b;
 [exact(imp_elim _ _ _ (and_right _ _ _ pair) P)|exact(imp_elim _ _ _ (and_left _ _ _ pair) P)].
Qed.
Lemma spend G a i t p k (B:derives G(Le(scale k)(ceiling i)))(D:derives G(output a t p k)):derives G(seen a (Succ i)t).
Proof.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2);[|exact D].
 unfold ArithmeticQuantifierBlocks.raise;rewrite seen_ren.
 match goal with |-derives (?P::?C) _=>pose proof(here C P) as o end.
 eapply put;[exact(and_left _ _ _ o)|]. eapply advance;[apply under;exact(ArithmeticBoundedQuantifierBlocks.push 2 _ _ _ B)|exact(and_right _ _ _ o)].
Qed.
Lemma positive_code G V R m H n e x y (M:derives G(TypingProgram.model V R m H))(D:derives G(fact H(Succ V) Context[n;e;x;y])):
 derives G(Le(Succ Zero)e).
Proof.
 eapply EquationView.inspect_step;[exact M|exact D|].
 intros k ok;destruct k;cbn in ok;try solve[exfalso;intuition discriminate].
 all:intros J f v mv fields child originals;eapply right_equality;[exact(fields 1)|].
 all:eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|apply ArithmeticPairDeductions.left_bound].
Qed.
Lemma apply_edge G a V H M n e x y b j (S:derives G(service a V H M))(E:derives G(fact H(Succ V) Context[n;e;x;y]))
 (pos:derives G(Le(Succ Zero)e))(B:derives G(Le(Add j e)M))(D:derives G(seen a j(choose b x y))):
 derives G(seen a (Add j e)(choose b y x)).
Proof.
 eapply view;[exact D|]. intros J f d p k mv old paid;rewrite seen_ren;cbn[rn].
 pose proof(mv _ S) as svc;rewrite service_ren in svc.
 pose proof(mv _ E) as step;rewrite fact_rename in step.
 assert (jM:derives J(Le(rn f j)(rn f M))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact(mv _ B)]).
 assert (plus:derives J(Le(Succ(rn f j))(Add(rn f j)(rn f e)))).
 { eapply left_equality;[apply ArithmeticExponentLaws.addition_one|apply ArithmeticAdditionOrder.right_monotone;exact(mv _ pos)]. }
 eapply grow;[exact plus|apply spend with(k:=k)(p:=p);[exact paid|]].
 destruct b;[eapply (move J _ _ _ _ (rn f n)(rn f e)(rn f x)(rn f y) true d)|eapply (move J _ _ _ _ (rn f n)(rn f e)(rn f x)(rn f y) false d)];first [exact svc|exact step|exact old|eapply transitive;[exact paid|apply ceiling_order;exact jM]].
Qed.
Print Assumptions positive_code.
Lemma action G a V R m H M F n e x y (T:derives G(TypingProgram.model V R m H))
 (rep:derives G(represents MeasuredStages.predicate a V M F))(S:derives G(service a V H M))(E:derives G(fact H(Succ V) Context[n;e;x;y])):
 derives G(TraceActions.action F M e x y).
Proof.
 pose proof(positive_code _ _ _ _ _ _ _ _ _ T E) as pos.
 apply TraceActions.introduce;intros J f j b mv room start.
 pose proof(mv _ rep) as tab;rewrite represents_ren in tab.
 pose proof(mv _ S) as svc;rewrite service_ren in svc.
 pose proof(mv _ E) as raw;rewrite fact_rename in raw.
 pose proof(ObservationGrid.read _ _ _ _ _ _ _ _ tab start) as r.
 eapply ObservationGrid.write;[exact tab|exact room|exact(StepWitnesses.endpoints _ _ _ _ _ _ _ b raw)|].
 eapply apply_edge;[exact svc|exact raw|exact(mv _ pos)|exact room|exact(and_right _ _ _ (and_right _ _ _ r))].
Qed.
Theorem steps G a V R m H M F (T:derives G(TypingProgram.model V R m H))
 (rep:derives G(represents MeasuredStages.predicate a V M F))(S:derives G(service a V H M)):derives G(EqualityTransport.steps V H F M).
Proof.
 pose proof(ObserverTable.push 4 _ _ T) as t;unfold ArithmeticQuantifierBlocks.raise in t;rewrite TypingViews.model_ren in t.
 pose proof(ObserverTable.push 4 _ _ rep) as r;unfold ArithmeticQuantifierBlocks.raise in r;rewrite represents_ren in r.
 pose proof(ObserverTable.push 4 _ _ S) as s;unfold ArithmeticQuantifierBlocks.raise in s;rewrite service_ren in s.
 apply ObserverTable.close_all,imp_intro;eapply action;[apply under;exact t|apply under;exact r|apply under;exact s|apply here].
Qed.
Print Assumptions steps.
