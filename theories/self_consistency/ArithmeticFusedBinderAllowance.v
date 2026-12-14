(** A literal context-head allowance that grows with retained binder depth.
    The seed bounds the initial head and each shifted declaration. The
    exponent grows by a fixed amount per binder, independently of the
    context and model codes produced along the way. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax
 ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticMultiplicationLaws
 ArithmeticPairDeductions ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticCallBounds ArithmeticCallSyntax
 ArithmeticTreeCodes ArithmeticNumeralDeductions ArithmeticCheckerProgram
 ArithmeticExponentLaws ArithmeticExponentialSlack ArithmeticNumericEnvelopes ArithmeticNumericSlack
 ArithmeticRawExponentBudget ArithmeticContextInsertionBounds.
Module ArithmeticFusedBinderAllowance.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
 ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation weight := ArithmeticRawExponentBudget.weight.
Local Abbreviation ambient := ArithmeticNumericEnvelopes.ambient.
Local Abbreviation ext := (binary StructuralCodes.GExtend).
Definition cap seed g := Exp (weight seed g).
Definition head seed g n X := envelope (weight seed g) (invoke Context [n;X]).

Lemma cap_ren seed g f : rename_term f (cap seed g) = cap (rename_term f seed) (rename_term f g).
Proof. reflexivity. Qed.
Lemma cap_sub seed g f : subst_term f (cap seed g) = cap (subst_term f seed) (subst_term f g).
Proof. reflexivity. Qed.
Lemma head_ren seed g n X f : rename_formula f (head seed g n X) =
 head (rename_term f seed) (rename_term f g) (rename_term f n) (rename_term f X).
Proof. unfold head; rewrite envelope_rename,ArithmeticCallSyntax.invoke_rename; reflexivity. Qed.
Lemma head_sub seed g n X f : subst_formula f (head seed g n X) =
 head (subst_term f seed) (subst_term f g) (subst_term f n) (subst_term f X).
Proof. unfold head,envelope; cbn [subst_formula subst_term];
 rewrite ArithmeticCallSyntax.numeral_subst,ArithmeticCallSyntax.invoke_subst; reflexivity. Qed.

Definition cap_monotone G seed g h (H:derives G (Le g h)) : derives G (Le (cap seed g) (cap seed h)).
Proof. unfold cap,weight; do 2 apply ArithmeticExponentLaws.monotone.
 apply ArithmeticNumericSlack.ambient_monotone,ArithmeticAdditionOrder.right_monotone;exact H. Defined.
Definition head_bound G seed g n X (H:derives G (head seed g n X)) :
 derives G (Le (invoke Context [n;X]) (cap seed g)).
Proof. eapply transitive; [apply ArithmeticAdditionCancellation.extend_right|exact H]. Defined.

Definition seed_envelope G seed g x (H:derives G (Le x seed)) : derives G (envelope (weight seed g) x).
Proof.
 eapply enlarge; [|apply ArithmeticNumericEnvelopes.value_envelope].
 - unfold weight; eapply transitive.
   + apply ArithmeticNumericSlack.ambient_monotone; eapply transitive;
     [exact H|apply ArithmeticAdditionCancellation.extend_right].
   + apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower.
Defined.
Definition start G seed n X (H:derives G (Le (invoke Context [n;X]) seed)) : derives G (head seed Zero n X).
Proof. exact (seed_envelope G seed Zero _ H). Defined.

Fixpoint successors k t := match k with 0 => t | S k => Succ (successors k t) end.
Definition add_constant k : forall G t, derives G (Eq (Add t (numeral k)) (successors k t)).
Proof.
 induction k; intros; cbn [numeral successors].
 - apply arithmetic,addition_zero.
 - eapply ArithmeticEquality.transitivity; [apply arithmetic,addition_successor|apply successor,IHk].
Defined.
Definition exponent_layers k : forall G t,
 derives G (Le (level k (Exp t)) (Exp (successors (2*k) t))).
Proof.
 induction k; intros; cbn [level].
 - apply reflexive.
 - replace (2*S k)%nat with (S (S (2*k))) by lia.
   eapply transitive; [apply next_monotone,IHk|apply ArithmeticExponentialSlack.next_exponential].
Defined.
Definition extension_gap G seed g : derives G (Le (level 5 (weight seed g)) (weight seed (Succ g))).
Proof.
 unfold weight; eapply transitive; [apply exponent_layers|apply ArithmeticExponentLaws.monotone].
 eapply left_equality; [apply add_constant|].
 eapply right_equality with (t:=Add (ambient (Add seed g)) (numeral 16)).
 - unfold ambient,ArithmeticNumericEnvelopes.ambient,ArithmeticNumericEnvelopes.exponent.
   eapply ArithmeticEquality.transitivity.
   + apply symmetry; apply arithmetic,multiplication_successor.
   + apply multiplication; [apply eq_reflexivity|apply successor;apply symmetry;apply arithmetic,addition_successor].
 - apply ArithmeticAdditionOrder.right_monotone,ArithmeticNumeralDeductions.order;lia.
Defined.

Definition extend G seed g n X V (H:derives G (head seed g n X)) (BV:derives G (Le V seed)) :
 derives G (head seed (Succ g) (Succ n) (ext X V)).
Proof.
 pose (e:=weight seed g).
 assert (small:derives G (Le (numeral 5) e)).
 { unfold e,weight; eapply transitive; [apply ArithmeticNumericEnvelopes.ambient_small|
     apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower]. }
 assert (NX:derives G (envelope e X)).
 { eapply ArithmeticRawExponentBudget.code_smaller; [exact (ArithmeticCallBounds.call_field G Context [n;X] 1)|exact H]. }
 assert (NN:derives G (envelope e (Succ n))).
 { eapply ArithmeticRawExponentBudget.code_smaller; [|exact H].
   eapply transitive; [apply ArithmeticPairDeductions.left_bound|
     apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]. }
 assert (NV:derives G (envelope e V)) by (apply seed_envelope;exact BV).
 assert (NE:derives G (envelope (level 2 e) (ext X V))).
 { apply pair_envelope.
   - exact (ArithmeticContextInsertionBounds.context_tag _ _ small).
   - apply pair_envelope; assumption. }
 eapply enlarge; [apply extension_gap|].
 change (derives G (envelope (level 3 (level 2 e)) (invoke Context [Succ n;ext X V]))).
 apply call_envelope; [eapply transitive; [exact small|apply level_increases]|].
 cbn [field_envelopes];repeat split;[eapply enlarge; [apply level_increases|exact NN]|exact NE].
Defined.
End ArithmeticFusedBinderAllowance.
Print Assumptions ArithmeticFusedBinderAllowance.extend.
