(** Compare the three stored histories after their first contraction. If
    the function endpoint is non-lambda, their last digits form precisely
    the application of the two child endpoints. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticParallelPassObservation
 ArithmeticParallelPassViewSyntax ArithmeticNormalHistorySyntax ArithmeticTypedSourceParallelContractum ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticApplicationHistoryGuard ArithmeticRawApplicationAgreement ArithmeticTypedEnvironmentSyntax ArithmeticLambdaWorkerProfile ArithmeticFactTransport.
Module ArithmeticNeutralApplicationResiduals.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation sub:=ArithmeticParallelPassViewSyntax.contracted.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation next0:=ArithmeticTypedSourceParallelContractum.next.
Local Abbreviation app:=(binary TApp).
Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda.
Definition row p n t x r u y L:=And (sub p t x y)(hist (p 0)(p 5) n y u r L).
Lemma row_ren p n t x r u y L f:rename_formula f (row p n t x r u y L)=row (ren f p)(rn f n)(rn f t)(rn f x)(rn f r)(rn f u)(rn f y)(rn f L).
Proof. unfold row;cbn [rename_formula];rewrite ArithmeticParallelPassViewSyntax.contracted_rename,ArithmeticNormalHistorySyntax.history_rename;reflexivity. Qed.
Theorem open_row G p n t x l r u B (H:derives G (next0 p n t x l r u))
 (use:forall K f y L,ext G K f->derives K (row (ren f p)(rn f n)(rn f t)(rn f x)(rn f r)(rn f u) y L)->derives K (rename_formula f B)):derives G B.
Proof.
 eapply ex_elim;[exact H|];match goal with |-derives (?V::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G V);pose proof (and_right _ _ _ (and_right _ _ _ (here K V))) as obs end.
 pose proof (and_left _ _ _ obs) as sy.
 eapply ex_elim;[eapply and_right;exact obs|].
 match goal with |-derives (?V::?K) _=>lazymatch K with map shift_formula ?K0=>pose (h:=ArithmeticSourceModelWitnesses.under_binder K0 V) end;pose proof (and_right _ _ _ (here K V)) as HH end.
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (use _ (fun i=>S(S i))(rn S (Var 0))(Var 0) (ArithmeticSourceStageSelection.compose _ _ _ _ _ m h));apply and_intro.
 - pose proof (h _ sy) as y;eapply (eq_rect _ (derives _) y);rewrite ArithmeticParallelPassViewSyntax.contracted_rename;unfold sub,ren,shift_term;repeat rewrite ArithmeticEquality.rename_term_comp;reflexivity.
 - eapply (eq_rect _ (derives _) HH);unfold shift_term,ren;repeat rewrite ArithmeticEquality.rename_term_comp;reflexivity.
Qed.
Local Ltac take m H:=let k:=fresh in pose proof (m _ H) as k;repeat first [rewrite frame_rename in k|rewrite row_ren in k|rewrite ArithmeticTypedSourceParallelContractum.next_rename in k|rewrite binary_rename in k|rewrite ArithmeticEquality.rename_term_comp in k];exact k.
Local Ltac eq_goal:=cbn [rename_formula];rewrite binary_rename.
Definition rows G p q s n t f a x r u v z y F A H I J
 (P:derives G (frame p)) (Q:derives G (frame q)) (S0:derives G (frame s))
 (E:derives G (Eq t (app f a))) (W:derives G (row p n t x r u y H)) (L:derives G (row q n f x r v F I)) (R:derives G (row s n a x r z A J))
 (N:derives G (Not (lam v))):derives G (Eq u (app v z)).
Proof.
 eapply (ArithmeticApplicationHistoryGuard.application G p q s n y F A u v z r H I J);[exact P|exact Q|exact S0|eapply and_right;exact W|eapply and_right;exact L|eapply and_right;exact R| |exact N].
 eapply (ArithmeticRawApplicationAgreement.application G p q s x f a);[exact P|exact Q|exact S0| |eapply and_left;exact L|eapply and_left;exact R].
 eapply ArithmeticFactTransport.transport;[|eapply and_left;exact W];repeat first [split|exact tt|apply eq_reflexivity|exact E].
Qed.
Local Ltac move_eq m E:=let e:=fresh in pose proof (m _ E) as e;cbn [rename_formula] in e;rewrite binary_rename in e;exact e.
Local Ltac move_not m N:=let k:=fresh in pose proof (m _ N) as k;unfold Not in k;cbn [rename_formula] in k;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in k;exact k.
Definition right G p q s n t f a x r u v z y F H I l
 (P:derives G (frame p)) (Q:derives G (frame q)) (S0:derives G (frame s)) (E:derives G (Eq t (app f a)))
 (W:derives G (row p n t x r u y H)) (L:derives G (row q n f x r v F I)) (R:derives G (next0 s n a x l r z)) (N:derives G (Not (lam v))):derives G (Eq u (app v z)).
Proof.
 eapply open_row;[exact R|];intros K g A J m rh;eq_goal.
 eapply (rows K (ren g p)(ren g q)(ren g s)(rn g n)(rn g t)(rn g f)(rn g a)(rn g x)(rn g r) _ _ _ (rn g y)(rn g F) A (rn g H)(rn g I) J);
 [take m P|take m Q|take m S0|move_eq m E|take m W|take m L|exact rh|move_not m N].
Qed.
Definition left G p q s n t f a x r u v z y H i l
 (P:derives G (frame p)) (Q:derives G (frame q)) (S0:derives G (frame s)) (E:derives G (Eq t (app f a)))
 (W:derives G (row p n t x r u y H)) (L:derives G (next0 q n f x i r v)) (R:derives G (next0 s n a x l r z)) (N:derives G (Not (lam v))):derives G (Eq u (app v z)).
Proof.
 eapply open_row;[exact L|];intros K g F I m lh;eq_goal.
 eapply (right K (ren g p)(ren g q)(ren g s)(rn g n)(rn g t)(rn g f)(rn g a)(rn g x)(rn g r) _ _ _ (rn g y) F (rn g H) I (rn g l));
 [take m P|take m Q|take m S0|move_eq m E|take m W|exact lh|take m R|move_not m N].
Qed.
Theorem compare G p q s n t f a x r u v z h i l
 (P:derives G (frame p)) (Q:derives G (frame q)) (S0:derives G (frame s)) (E:derives G (Eq t (app f a)))
 (W:derives G (next0 p n t x h r u)) (L:derives G (next0 q n f x i r v)) (R:derives G (next0 s n a x l r z)) (N:derives G (Not (lam v))):derives G (Eq u (app v z)).
Proof.
 eapply open_row;[exact W|];intros K g y H m wh;eq_goal.
 eapply (left K (ren g p)(ren g q)(ren g s)(rn g n)(rn g t)(rn g f)(rn g a)(rn g x)(rn g r) _ _ _ y H (rn g i)(rn g l));
 [take m P|take m Q|take m S0|move_eq m E|exact wh|take m L|take m R|move_not m N].
Qed.
End ArithmeticNeutralApplicationResiduals.
Print Assumptions ArithmeticNeutralApplicationResiduals.compare.
