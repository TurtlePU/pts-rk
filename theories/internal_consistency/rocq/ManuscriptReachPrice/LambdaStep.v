(** Prices for the literal abstraction request. The declaration is cut at the
    old cutoff. Its active subject is shifted exactly once for the body. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticDevelopedRawValueBound ArithmeticProjectedRawInput
 ArithmeticShiftPolynomial ArithmeticPairSquaring ArithmeticTermTowerBounds ArithmeticBinaryConstructors ArithmeticCallBounds.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptPassTelescope Require SurvivorStep.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptOperandWeakening Require Install Conversion.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptCompactPrice Require Budget.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptRoundPropagation Require Room.
From ManuscriptDeletionWalk Require Import Invariant Services Rules Abstraction Binder AbstractionView LambdaRule.
From ManuscriptCompactBinder Require AtSlot Lambda Charge.
From ManuscriptReachPrice Require Guard.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G x y := (derives G (Le x y)).
Local Abbreviation act f := (mapped (rename_term f)).
Local Abbreviation source a := (coords intro_lam a 0).
Local Abbreviation guard p a w := (Guard.state (p 30) (w 2) (source a) w).
Local Abbreviation site G p a w t := (SurvivorStep.site G (bank p) (w 1) (w 2)
 (a 1) (w 3) (w 5) (t 5) (a 5) (t 0)).
Local Abbreviation ty p w t := (LookupBanks.rows (bank p) 8 Shift [Zero;w 7;t 7]).
Local Ltac part h := first [exact h | exact (and_left _ _ _ h) |
 let rest := constr:(and_right _ _ _ h) in part rest].

Lemma body_count G mid a w (incoming : derives G (Guard.state mid (w 2) (source a) w)) :
 le G (Add (Succ (w 2)) (a 8)) mid.
Proof.
 eapply Guard.spend; [exact (Guard.count _ _ _ _ _ incoming)|].
 exact (child_code G CAbstraction [a 3;a 4;a 5;a 6;a 7;a 8] 5 ltac:(cbn;lia)).
Qed.

Lemma raw_fields G (p a w : env) (data : LambdaRule.packet G p a w)
 (old : le G (p 0) (p 30)) (incoming : derives G (guard p a w)) :
 (Install.fit G (it 34 (p 30)) [w 1;w 5;a 5] * le G (a 9) (p 30))%type.
Proof.
 destruct data as [[[[env0 parent] rank] body] fits].
 pose (req := and_left _ _ _ parent).
 assert (depth_eq : derives G (Eq (a 0) (Succ (w 1)))) by (part req).
 pose (depth := ArithmeticCallBounds.forget_successor _ _ _
   (left_equality _ _ _ _ depth_eq (ArithmeticCallBounds.forget_successor _ _ _
     (Workspace.field _ _ _ _ _ 0 body)))).
 pose (annotation := transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _
   (ArithmeticBinaryConstructors.second_bound G GExtend (a 1) (a 5))) (Workspace.field _ _ _ _ _ 1 body)).
 pose (grade := transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _
   (ArithmeticBinaryConstructors.second_bound G GExtend (a 2) (a 9))) (Workspace.field _ _ _ _ _ 2 body)).
 split; [|exact (transitive _ _ _ _ grade old)].
 pose (bound := transitive _ _ _ _ old (ArithmeticTermTowerBounds.increasing 34 G (p 30))).
 apply Conversion.cons_fit; [exact (transitive _ _ _ _ depth bound)|].
 apply Conversion.cons_fit; [|apply Conversion.cons_fit; [exact (transitive _ _ _ _ annotation bound)|apply Conversion.nil_fit]].
 exact (transitive _ _ _ _ (Guard.small _ _ _ _ _ incoming)
   (ArithmeticTermTowerBounds.height_monotone 32 34 ltac:(lia) G (p 30))).
Qed.

Theorem declaration G p a w t (data : LambdaRule.packet G p a w)
 (old : le G (p 0) (p 30)) (incoming : derives G (guard p a w)) (actual : site G p a w t) :
 le G (t 0) (Guard.seed (p 30)).
Proof.
 pose (F := Install.at_field _ _ _ (fst (raw_fields _ _ _ _ data old incoming))).
 destruct data as [[[[env0 parent] rank] body] fits].
 pose (raw := raw_banks _ p env0).
 assert (su : ArithmeticProjectedRawInput.scoped G (w 1) (w 5)).
 { exists (bank p 2), (bank p 3); split;
   [exact (model_at raw 2 ltac:(cbn;auto 8))|exact (SurvivorStep.operand actual)]. }
 assert (st : ArithmeticProjectedRawInput.scoped G (Succ (w 1)) (a 5)).
 { exists (bank p 4), (bank p 5); split;
   [exact (model_at raw 4 ltac:(cbn;tauto))|exact (SurvivorStep.before actual)]. }
 exact (ArithmeticDevelopedRawValueBound.at_value G (bank p 4) (bank p 5) (it 32 (p 30))
   (w 1) (w 2) (w 5) (a 5) (t 0) (model_at raw 4 ltac:(cbn;tauto))
   (SurvivorStep.declaration actual) su st (SurvivorStep.cut actual) (F 0) (F 1) (F 2)).
Qed.

Theorem fields G p a w t (data : LambdaRule.packet G p a w)
 (old : le G (p 0) (p 30)) (incoming : derives G (guard p a w)) (actual : site G p a w t)
 (physical : derives G (shifts p a w t)) (type_shift : derives G (ty p w t)) :
 Install.fit G (Guard.price (p 30) (Succ (w 2))) (Lambda.fields a w t).
Proof.
 exact (AtSlot.price G p a w t (p 30) (Guard.seed (p 30)) (w 2) data old
   (Guard.small _ _ _ _ _ incoming) (reflexive _ _) (Guard.funds _ _ _ _ _ incoming)
   actual physical type_shift).
Qed.

Lemma after_shift G p a w t (env0 : derives G (fixed p)) (incoming : derives G (guard p a w))
 (physical : derives G (shifts p a w t)) :
 le G (t 5) (Guard.subject (p 30) (Succ (w 2))).
Proof.
 apply (Guard.shifted _ _ _ _ _ (Guard.active _ _ _ _ _ incoming)).
 exact (ArithmeticShiftPolynomial.bound _ _ _ _ _ _ (model_at (raw_banks _ p env0) 10 ltac:(cbn;tauto))
   (and_left _ _ _ physical)).
Qed.

Definition body (a w t : env) q := Abstraction.state a w (Binder.witness t q).
Lemma child G mid (a w t : env) q
 (count : le G (Add (Succ (w 2)) (a 8)) mid)
 (active : le G (t 5) (Guard.subject mid (Succ (w 2))))
 (paid : Install.fit G (Guard.price mid (Succ (w 2))) (Lambda.fields a w t))
 (key : le G q (ArithmeticPairSquaring.square (w 9))) :
 derives G (Guard.state mid (body a w t q 2) (body_row a 0) (body a w t q)).
Proof.
 apply Guard.pack; [exact count | exact active |].
 pose (F := Install.at_field _ _ _ paid).
 change (Install.fit G (Guard.price mid (Succ (w 2)))
   [TypingProgram.extend (w 3) (t 0);TypingProgram.extend (w 4) (a 9);q;t 7;w 8]).
 apply Conversion.cons_fit; [exact (F 1)|]. apply Conversion.cons_fit; [exact (F 2)|].
 apply Conversion.cons_fit; [exact (transitive _ _ _ _ key (F 3))|].
 apply Conversion.cons_fit; [exact (F 5)|]. apply Conversion.cons_fit; [exact (F 6)|apply Conversion.nil_fit].
Qed.

(** Direct callback for [Body.with_raised]. Its bound belongs to the same
    key as the paired typing and label row opened by [Result.open_proof]. *)
Theorem at_body G p a w t (data : LambdaRule.packet G p a w)
 (old : le G (p 0) (p 30)) (incoming : derives G (guard p a w)) (actual : site G p a w t)
 (physical : derives G (shifts p a w t)) (type_shift : derives G (ty p w t)) :
 forall J f, moves G J f -> forall q, le J q (ArithmeticPairSquaring.square (rename_term f (w 9))) ->
 let child_state := body (act f a) (act f w) (act f t) q in
 derives J (Guard.state (rename_term f (p 30)) (child_state 2) (body_row (act f a) 0) child_state).
Proof.
 pose (paid := fields _ _ _ _ _ data old incoming actual physical type_shift).
 pose (count := body_count _ _ _ _ incoming).
 destruct data as [[[[env0 parent] rank] row] fits].
 pose (active := after_shift _ _ _ _ _ env0 incoming physical).
 intros J f m q sq. apply child; [exact (m _ count) | exact (m _ active) | |exact sq].
 pose (F := Install.at_field _ _ _ paid).
 unfold Lambda.fields, Charge.fields.
 repeat match goal with
 | |- Install.fit _ _ (_ :: _) => apply Conversion.cons_fit
 | |- Install.fit _ _ [] => exact (Conversion.nil_fit _ _)
 end.
 all: first [exact (m _ (F 0))|exact (m _ (F 3))|exact (m _ (F 4))|
             exact (m _ (F 5))|exact (m _ (F 6))|idtac].
 - pose proof (m _ (F 1)) as E.
   change (le J (rename_term f (TypingProgram.extend (w 3) (t 0)))
     (Guard.price (rename_term f (p 30)) (Succ (rename_term f (w 2))))) in E.
   unfold TypingProgram.extend in E; rewrite ArithmeticBinaryConstructors.binary_rename in E; exact E.
 - pose proof (m _ (F 2)) as E.
   change (le J (rename_term f (TypingProgram.extend (w 4) (a 9)))
     (Guard.price (rename_term f (p 30)) (Succ (rename_term f (w 2))))) in E.
   unfold TypingProgram.extend in E; rewrite ArithmeticBinaryConstructors.binary_rename in E; exact E.
Qed.
Print Assumptions declaration.
Print Assumptions fields.
Print Assumptions at_body.
