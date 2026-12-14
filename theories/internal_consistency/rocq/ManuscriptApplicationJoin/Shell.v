(** Price precisely the eight physical fields of the certificate written by
    Join.write. The selected proofs occupy slots six and seven. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptPricedJoin Require Key.
From ManuscriptOperandWeakening Require Install.
From ManuscriptApplicationJoin Require Join.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition fields (a t:env):=[a 3;a 4;t 6;t 7;t 0;t 1].
Definition height:=Storage.steps 21.
Local Definition syntax:=Key.unary_key CApplication
 (fold_right Key.pair (Key.symbol GEmpty)(map Key.field [0;1;2;3;4;5;6;7])).
Lemma exact_fee:Key.fee syntax=21. Proof. reflexivity. Qed.
Theorem charge G a t cf cu z (six_fields:Install.fit G(Q z)(fields a t))
 (operator:le G cf(Q z))(operand:le G cu(Q z)):
 le G(Join.key a t cf cu)(Q(height z)).
Proof.
 pose(v:=RoundLogic.fields(fields a t++[cf;cu])(fun _=>Zero)).
 apply(Key.paid syntax G v z).
 intros [|[|[|[|[|[|[|[|i]]]]]]]];first[exact operator|exact operand|apply zero|
  apply six_fields;unfold fields;cbn;tauto].
Qed.
Print Assumptions charge.
