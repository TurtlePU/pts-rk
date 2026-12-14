(** Successive operand donors use physical digits of a numerical tower.
    The parent body's own Code depth pays for the next numerical position. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticSourceModelWitnesses
 ArithmeticSourceStageSelection ArithmeticOriginalModelExistence ArithmeticFiniteSetActions ArithmeticTermTowerBounds ArithmeticDomainSyntax ArithmeticEquality.
From ManuscriptArithmeticPass Require Import TowerSampling.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptErasureSubstitute Require OperandBudget.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Local Lemma cap_ren f t : rn f (cap t)=cap(rn f t).
Proof. reflexivity. Qed.
Definition stride:=832.

Definition next G V H z n k t a b F
 (tower:derives G(valid z)) (top_room:derives G(Le(index stride z V)(top z)))
 (source:derives G(erases V H (Succ n)t a)) (cut:derives G(Le k n)) (current:derives G(selected stride z k b))
 (use:forall J f b',moves G J f -> derives J(Le b'(rn f(maximum z))) ->
   derives J(selected stride(map_window(rn f)z)(Succ(rn f k))b') ->
   derives J(Le(ArithmeticTermTowerBounds.iterate stride(rn f b))b') -> derives J(rename_formula f F)):derives G F.
Proof.
 refine(OperandBudget.next stride G z k b F tower _ current use).
 eapply transitive;[apply index_mono|exact top_room].
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,cut|
 exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 0 source))].
Qed.

Definition with_raw G b F
 (use:forall J f r,moves G J f -> derives J(Le r(cap(Succ(rn f b)))) ->
   derives J(model(rn f b)r(Succ(rn f b))) -> derives J(rename_formula f F)):derives G F.
Proof. eapply ex_elim;[exact(ArithmeticOriginalModelExistence.exists_model G b(Succ b))|].
 apply(use _ S (Var 0));[intros A a;apply under,renaming,a|eapply and_left;apply here|eapply and_right;apply here]. Qed.

Definition with_six G b r F
 (use:forall J f h,moves G J f -> derives J(Le h(cap(Succ(rn f b)))) ->
   derives J(TypingProgram.model(rn f b)(rn f r)(Succ(rn f b))h) -> derives J(rename_formula f F)):derives G F.
Proof. eapply ex_elim;[exact(TypingProgram.build G b r(Succ b))|].
 apply(use _ S (Var 0));[intros A a;apply under,renaming,a|eapply and_left;apply here|eapply and_right;apply here]. Qed.

Definition models G b F
 (use:forall J f r h,moves G J f -> derives J(Le r(cap(Succ(rn f b)))) ->
   derives J(Le h(cap(Succ(rn f b)))) -> derives J(model(rn f b)r(Succ(rn f b))) ->
   derives J(TypingProgram.model(rn f b)r(Succ(rn f b))h) -> derives J(rename_formula f F)):derives G F.
Proof.
 eapply(with_raw G b);intros J f r mv bound raw.
 eapply(with_six J (rn f b)r);intros I g h mg hb six.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(mg _ bound) as rb;cbn [rename_formula] in rb;rewrite cap_ren in rb;cbn [rn] in rb.
 pose proof(mg _ raw)as md;rewrite model_rename in md;cbn [rn] in md.
 rewrite !ArithmeticEquality.rename_term_comp in rb,md,hb,six.
 exact(use I (fun i=>g(f i))(rn g r)h(ArithmeticSourceStageSelection.compose _ _ _ _ _ mv mg) rb hb md six).
Qed.
Print Assumptions next.
Print Assumptions models.
