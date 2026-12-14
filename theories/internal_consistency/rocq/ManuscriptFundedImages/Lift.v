(** The domain image and every under-binder call share one chosen replacement. *)
From Stdlib Require Import List.
From ManuscriptFundedImages Require Donor.
From ManuscriptCutScope Require Board Reserve Banks.
From ManuscriptCutTip Require Scoped.
From ManuscriptFundedDepth Require Depth.
From ManuscriptFundedSource Require Fees.
From ManuscriptFundedEntrance Require Original.
From ManuscriptFormationGraph Require CutFrames CutBranches.
From ManuscriptErasureSubstitute Require Links RawWrites.
From ManuscriptArithmeticPass Require PassFunding Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticDomainSyntax ArithmeticTermTowerBounds
 ArithmeticShiftEnvelopes ArithmeticSourceModelWitnesses ArithmeticFormulaActions ArithmeticDigitSubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Definition row (mode:bool)(e w:env) y:=if mode then fact(e 6)(Succ(e 5))Shift[Zero;w 4;y] else Eq(w 4)y.
Definition result mode(e w:env):=BEx(e 7)(row mode(act S e)(act S w)(Var 0)).
Lemma moved mode e w f:rename_formula f(result mode e w)=result mode(act f e)(act f w).
Proof. destruct mode;unfold result,row,BEx,act;cbn [rename_formula];rewrite ?fact_rename;cbn [map rename_term lift_rename];
 change (rename_term (lift_rename f) (rename_term S _)) with (rename_term (lift_rename f)(shift_term (w 4))) || idtac;
 unfold shift_term;repeat rewrite ArithmeticEquality.rename_term_comp;reflexivity. Qed.
Lemma put G mode e w y (fee:derives G(Le y(e 7)))(r:derives G(row mode e w y)):derives G(result mode e w).
Proof.
 apply(ex_intro _ _ y);destruct mode;unfold inst,result,row,BEx,act;cbn [subst_formula];rewrite ?fact_subst;
 cbn [map subst_term replace_zero];fold shift_term;rewrite ?ArithmeticEquality.instantiate_shift_term;exact(and_intro _ _ _ fee r).
Qed.
Theorem read G mode e w Z (has:derives G(result mode e w))
 (use:forall J f,mv G J f->forall y,derives J(Le y(rn f(e 7)))->derives J(row mode(act f e)(act f w)y)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact has|]. match goal with |-derives (?A :: ?I) _=>pose(r:=here I A)end.
 exact(use _ S(ArithmeticSourceModelWitnesses.under_binder _ _)(Var 0)(and_left _ _ _ r)(and_right _ _ _ r)).
Qed.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Theorem select G mode e w tape seed base g n
 (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))(fee:derives G(Fees.conditions e))
 (root:derives G(Original.data e base g))(trace:derives G(CutFrames.traces mode e w tape seed))
 (at_depth:derives G(fact(e 2)(Succ(e 1))Natural[w 0;n])):derives G(result mode e w).
Proof.
 assert(d:Depth.facts G mode e w base n).
 { eapply(Depth.from_frame G mode e w tape seed base n setup geo trace);first[exact at_depth|part root]. }
 destruct mode.
 - eapply(Donor.open_at G e w tape seed base g _ _ setup geo fee root trace (Depth.crossings d)(Depth.current d)).
   intros J f m R S T W small cs pt sc;rewrite moved.
   pose proof(m _ fee)as F;rewrite Fees.moved in F.
   pose(bill:=Reserve.at_schedule J _ _ (and_left _ _ _ F)).
   pose(cost:=transitive _ _ _ _ (snd(Board.prices J W))bill).
   eapply(PassFunding.open_original J(rn f(e 7)));intros K u next H compact _;rewrite moved.
   pose proof(next _ small)as sm;pose proof(next _ sc)as arg;rewrite model_rename in sm;rewrite fact_rename in arg.
   pose proof(next _ cost)as price;cbn [rename_formula]in price;rewrite ArithmeticShiftEnvelopes.limit_rename in price.
   eapply(Links.zero_shift K _ _ _ _ _ _ _ sm compact price arg).
   intros I l y mv0 sh;rewrite moved.
   change (derives K(model(rn u(rn f(e 7)))H(Succ(rn u(rn f(e 7)))))) in compact.
   pose proof(m _ setup)as st;rewrite CutBranches.setup_ren in st.
   pose proof(next _ (and_left _ _ _(and_left _ _ _ st)))as raw0;rewrite model_rename in raw0.
   pose proof(mv0 _ raw0)as raw;rewrite model_rename in raw.
   pose proof(mv0 _ compact)as cm;rewrite model_rename in cm.
   pose(room:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 1024 J (rn f(e 7)))(and_left _ _ _(and_right _ _ _ F))).
   apply(put I true _ _ y);[exact(Workspace.field _ _ _ _ _ 2 sh)|].
   exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (mv0 _ (next _ room))cm raw sh).
 - eapply put;[eapply transitive;[exact(and_right _ _ _(Depth.amount d))|part geo]|apply eq_reflexivity].
Qed.
Print Assumptions select.
