(** Compose actual EA padded bounds through the original tuple/call encoding.
    Every field and literal opcode receives a proved exponential bound. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder
  ArithmeticAdditionCancellation ArithmeticExponentLaws ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticCheckerProgram
  ArithmeticNumeralDeductions ArithmeticNumeralExponent ArithmeticPairEnvelope.
Module ArithmeticCallEnvelope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
  ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticTreeCodes.ArithmeticTreeCodes
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticPairEnvelope.ArithmeticPairEnvelope.
Fixpoint level k e:=match k with 0=>e|S k=>next (level k e) end.
Lemma level_rename k e f : rename_term f (level k e)=level k (rename_term f e).
Proof. induction k;cbn [level next rename_term];rewrite ?IHk;reflexivity. Qed.
Lemma level_subst k e s : subst_term s (level k e)=level k (subst_term s e).
Proof. induction k;cbn [level next subst_term];rewrite ?IHk;reflexivity. Qed.
Lemma envelope_rename e x f : rename_formula f (envelope e x)=envelope (rename_term f e) (rename_term f x).
Proof. unfold envelope;cbn [rename_formula rename_term];rewrite numeral_rename;reflexivity. Qed.
Definition enlarge G e d x (H:derives G (Le e d)) (HX:derives G (envelope e x)) : derives G (envelope d x).
Proof. eapply transitive;[exact HX|apply ArithmeticExponentLaws.monotone;exact H]. Defined.
Definition next_increases G e : derives G (Le e (next e)).
Proof. eapply transitive;[apply successor_right,reflexive|apply extend_right]. Defined.
Definition next_monotone G e d (H:derives G (Le e d)) : derives G (Le (next e) (next d)).
Proof. apply ArithmeticAdditionOrder.monotone;apply successor_monotone;exact H. Defined.
Definition level_increases k : forall G e,derives G (Le e (level k e)).
Proof. induction k;intros;[apply reflexive|eapply transitive;[apply IHk|apply next_increases]]. Defined.
Definition level_monotone k : forall G e d,derives G (Le e d)->derives G (Le (level k e) (level k d)).
Proof. induction k;intros G e d H;[exact H|apply next_monotone,IHk,H]. Defined.
Definition small_literal G e n (HN:n<=16) (HE:derives G (Le (numeral 5) e)) : derives G (envelope e (numeral n)).
Proof.
  eapply enlarge;[exact HE|].
  unfold envelope;eapply left_equality;[apply symmetry,ArithmeticNumeralDeductions.add|].
  eapply right_equality;[apply symmetry;exact (ArithmeticNumeralExponent.power 5 G)|].
  apply ArithmeticNumeralDeductions.order;change (n+16<=32);lia.
Defined.
Fixpoint field_envelopes G e xs : Type:=match xs with
  | []=>unit | x::xs=>(derives G (envelope e x)*field_envelopes G e xs)%type end.
Definition tuple_envelope xs : forall G e,derives G (Le (numeral 5) e)->
  field_envelopes G e xs->derives G (envelope (level (length xs) e) (tuple_term xs)).
Proof.
  induction xs as [|x xs IH];intros G e HE HX.
  - exact (small_literal G e 0 ltac:(lia) HE).
  - apply pair_envelope.
    + eapply enlarge;[apply level_increases|exact (fst HX)].
    + apply IH;[exact HE|exact (snd HX)].
Defined.
Definition call_envelope G e op xs (HE:derives G (Le (numeral 5) e))
  (HX:field_envelopes G e xs) :
  derives G (envelope (level (S (length xs)) e) (invoke op xs)).
Proof.
  apply pair_envelope.
  - eapply enlarge;[apply level_increases|apply small_literal;[destruct op;cbn;lia|exact HE]].
  - apply tuple_envelope;assumption.
Defined.
Definition call_bound G e op xs (HE:derives G (Le (numeral 5) e))
  (HX:field_envelopes G e xs) :
  derives G (Le (invoke op xs) (Exp (level (S (length xs)) e))).
Proof. eapply transitive;[apply extend_right|exact (call_envelope G e op xs HE HX)]. Defined.
End ArithmeticCallEnvelope.
Print Assumptions ArithmeticCallEnvelope.tuple_envelope.
Print Assumptions ArithmeticCallEnvelope.call_envelope.
Print Assumptions ArithmeticCallEnvelope.call_bound.
