(** Keep actual source and destination prefixes together with their depth
    equalities. Their origins stay fixed when a binder is entered. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticFactTransport ArithmeticTypedOffsetPrefix ArithmeticTypingOffsetParameters ArithmeticBoundedWorkerLimitActions.
Module ArithmeticBinderPrefixes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition state P Q m C n D d k E l F:=And (Eq k (Add m d))
 (And (Eq l (Add n d)) (And (ArithmeticTypedOffsetPrefix.state P m C d E)
 (ArithmeticTypedOffsetPrefix.state Q n D d F))).
Lemma state_bounded P Q m C n D d k E l F : bounded (state P Q m C n D d k E l F).
Proof. unfold state;apply bounded_and;[constructor|apply bounded_and;[constructor|apply bounded_and;apply ArithmeticTypedOffsetPrefix.state_bounded]]. Qed.
Lemma state_rename P Q m C n D d k E l F f : rename_formula f (state P Q m C n D d k E l F)=state
 (ArithmeticTypingOffsetParameters.rename_parameters f P) (ArithmeticTypingOffsetParameters.rename_parameters f Q)
 (rename_term f m) (rename_term f C) (rename_term f n) (rename_term f D) (rename_term f d)
 (rename_term f k) (rename_term f E) (rename_term f l) (rename_term f F).
Proof. unfold state;cbn [rename_formula rename_term];rewrite !ArithmeticTypedOffsetPrefix.state_rename;reflexivity. Qed.
Lemma state_subst P Q m C n D d k E l F f : subst_formula f (state P Q m C n D d k E l F)=state
 (ArithmeticTypingOffsetParameters.subst_parameters f P) (ArithmeticTypingOffsetParameters.subst_parameters f Q)
 (subst_term f m) (subst_term f C) (subst_term f n) (subst_term f D) (subst_term f d)
 (subst_term f k) (subst_term f E) (subst_term f l) (subst_term f F).
Proof. unfold state;cbn [subst_formula subst_term];rewrite !ArithmeticTypedOffsetPrefix.state_subst;reflexivity. Qed.
Definition fields_refl G xs : ArithmeticFactTransport.fields G xs xs.
Proof. induction xs;cbn [ArithmeticFactTransport.fields];[exact tt|split;[apply eq_reflexivity|exact IHxs]]. Defined.
Definition first G R B op k k' xs (HK:derives G (Eq k k'))
 (HF:derives G (fact R B op (k::xs))) : derives G (fact R B op (k'::xs)).
Proof. exact (ArithmeticFactTransport.transport G R B op (k::xs) (k'::xs) (HK,fields_refl G xs) HF). Defined.
Definition second G R B op a k k' xs (HK:derives G (Eq k k'))
 (HF:derives G (fact R B op (a::k::xs))) : derives G (fact R B op (a::k'::xs)).
Proof. exact (ArithmeticFactTransport.transport G R B op (a::k::xs) (a::k'::xs) (eq_reflexivity G a,(HK,fields_refl G xs)) HF). Defined.
Definition extended_depth G k m d (HK:derives G (Eq k (Add m d))) : derives G (Eq (Succ k) (Add m (Succ d))).
Proof. eapply transitivity;[apply successor;exact HK|apply symmetry;apply arithmetic,addition_successor]. Defined.
Definition extend G P Q m C n D d k E l F A T
 (HP:derives G (state P Q m C n D d k E l F))
 (PS:derives G (ArithmeticTypedOffsetPrefix.state P m C (Succ d) (binary GExtend E A)))
 (PT:derives G (ArithmeticTypedOffsetPrefix.state Q n D (Succ d) (binary GExtend F T))) :
 derives G (state P Q m C n D (Succ d) (Succ k) (binary GExtend E A) (Succ l) (binary GExtend F T)).
Proof.
 apply and_intro;[apply extended_depth;eapply and_left;exact HP|].
 apply and_intro;[apply extended_depth;eapply and_left;eapply and_right;exact HP|apply and_intro;assumption].
Defined.
End ArithmeticBinderPrefixes.
Print Assumptions ArithmeticBinderPrefixes.state_bounded.
Print Assumptions ArithmeticBinderPrefixes.extend.
