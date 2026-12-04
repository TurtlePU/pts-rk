(** Compile scope for literal native terms in an actual bounded original
    checker. The original table supplies its model and a numeric width.
    Every binary digit and scope row is constructed from its own clause. *)
From Stdlib Require Import List Lia Arith.PeanoNat NArith PArith.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes CodeSubstitution
 ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNumeralDeductions ArithmeticOrderDeductions
 ArithmeticNumericConstructors ArithmeticPositiveCases ArithmeticScopeConstructors ArithmeticBinaryConstructors.
From ManuscriptArithmeticEquations Require Import AgreementBounds AgreementNames.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition scope_width k:=numeral (tree_cap (3+k)).
Lemma two_fields J k op x y (X:fits J k x) (Y:fits J k y) :
 derives J (Le (invoke op [x;y]) (scope_width k)).
Proof.
 unfold scope_width,invoke;cbn [tuple_term];apply fit_order,fit_pair.
 - apply fit_num;eapply Nat.le_trans;[|apply cap_large];destruct op;cbn;lia.
 - apply fit_pair;[eapply fit_weaken;[|exact X];lia|].
   apply fit_pair;[exact Y|apply (fit_num _ _ 0);lia].
Defined.

Definition bit (odd:bool) p:=if odd then xI p else xO p.
Lemma positive_fits p : Pos.to_nat p<=ArithmeticTreeCodes.encode (encode_positive p).
Proof.
 induction p;cbn [encode_positive ArithmeticTreeCodes.encode tag_number];try reflexivity;
 rewrite ?Pos2Nat.inj_xI,?Pos2Nat.inj_xO;unfold pair;nia.
Qed.
Lemma bit_value J odd p :
 named J (ArithmeticPositiveCases.value odd (numeral (Pos.to_nat p))) (Pos.to_nat (bit odd p)).
Proof.
 destruct odd;unfold bit,ArithmeticPositiveCases.value,named;rewrite ?Pos2Nat.inj_xI,?Pos2Nat.inj_xO;
 replace (2*Pos.to_nat p) with (Pos.to_nat p+Pos.to_nat p) by lia;
 [apply ArithmeticEquality.successor|];apply ArithmeticNumeralDeductions.add.
Defined.
Section Checker.
Variables (J:list formula) (k:nat) (W R:term).
Context (model:derives J (ArithmeticCheckerFacts.model W R (Succ W)))
 (room:derives J (Le (scope_width k) W)).
Local Ltac pay := eapply ArithmeticOrderDeductions.transitive;[apply two_fields|exact room].
Definition numeral_positive p (P:code_size (encode_positive p)<=k) :
 fits J k (numeral (Pos.to_nat p)) :=
 fit_num _ _ _ (Nat.le_trans _ _ _ (positive_fits p)
  (Nat.le_trans _ _ _ (tree_price (encode_positive p)) (cap_mono _ _ P))).
Definition digit_row odd p (size:code_size (encode_positive (bit odd p))<=k)
 (child:derives J (fact R (Succ W) Positive [literal (encode_positive p);numeral (Pos.to_nat p)])) :
 derives J (fact R (Succ W) Positive [literal (encode_positive (bit odd p));numeral (Pos.to_nat (bit odd p))]).
Proof.
 pose (v:=ArithmeticPositiveCases.value odd (numeral (Pos.to_nat p))).
 pose proof (bit_value J odd p) as E.
 assert (X:fits J k v).
 { exists (Pos.to_nat (bit odd p));split;[exact E|].
   exact (snd (projT2 (numeral_positive (bit odd p) size))).
 }
 eapply two_equal;[apply eq_reflexivity|exact E|].
 change (derives J (fact R (Succ W) Positive [literal (encode_positive (bit odd p));v])).
 assert (C:literal (encode_positive (bit odd p))=ArithmeticPositiveCases.constructor odd (literal (encode_positive p)))
   by (destruct odd;reflexivity).
 rewrite C. apply (ArithmeticNumericConstructors.digit J odd W R _ _ model child).
 pay;[rewrite <-C;apply fit_literal;exact size|exact X].
Defined.
Lemma positive_row p : code_size (encode_positive p)<=k ->
 derives J (fact R (Succ W) Positive [literal (encode_positive p);numeral (Pos.to_nat p)]).
Proof.
 induction p as [p IH|p IH|];intro Size.
 - apply (digit_row true p Size),IH;cbn [encode_positive code_size] in Size;lia.
 - apply (digit_row false p Size),IH;cbn [encode_positive code_size] in Size;lia.
 - apply ArithmeticNumericConstructors.one;[exact model|pay];apply (fit_num J k 1);
   pose proof (cap_large k);lia.
Defined.
Lemma natural_row n : code_size (encode_nat n)<=k ->
 derives J (fact R (Succ W) Natural [nc n;numeral n]).
Proof.
 pose proof (Nat2N.id n) as E;destruct (N.of_nat n) as [|p] eqn:C.
 - cbn in E;subst n;intro Sz;apply ArithmeticNumericConstructors.zero;[exact model|pay];apply (fit_num J k 0);lia.
 - rewrite <-E;unfold nc,encode_nat;rewrite N2Nat.id;intro Sz.
   change (derives J (fact R (Succ W) Natural [literal (encode_positive p);numeral (Pos.to_nat p)])).
   eapply ArithmeticNumericConstructors.from_positive;[exact model|apply positive_row,Sz|pay].
   + apply fit_literal,Sz.
   + apply numeral_positive,Sz.
Defined.
Lemma scope_row n (s:Term nat n) : n+code_size (encode_term s)<=k ->
 derives J (fact R (Succ W) Scope [numeral n;quoted_term s]).
Proof.
 intro Sz. assert (head_room:forall n (t:Term nat n),n+code_size (encode_term t)<=k ->
 derives J (Le (invoke Scope [numeral n;quoted_term t]) W)) by
 (intros d t Small;pay;[apply fit_num;eapply Nat.le_trans;[|apply cap_index];lia|apply fit_literal;lia]).
 revert Sz;induction s;intro Sz;
 match goal with |- derives _ (fact _ _ Scope [numeral ?d;quoted_term ?t]) =>
  pose proof (head_room d t Sz) as address end;
 cbn [encode_term code_size] in Sz.
 - eapply (ArithmeticScopeConstructors.leaf _ false _ _ _ _ (numeral _));
   [exact model|apply natural_row;lia|apply eq_reflexivity|exact address].
 - eapply (ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.PiNode);
   [exact model|apply IHs1;lia|apply IHs2;lia|exact address].
 - eapply (ArithmeticScopeConstructors.leaf _ true _ _ _ _ (numeral _));
   [exact model|apply natural_row;lia|exact (ArithmeticNumeralDeductions.order n (S (fin_number f)) (fin_number_bound f) J)|exact address].
 - eapply (ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.LamNode);
   [exact model|apply IHs1;lia|apply IHs2;lia|exact address].
 - eapply (ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.AppNode);
   [exact model|apply IHs1;lia|apply IHs2;lia|exact address].
Defined.
End Checker.
Print Assumptions scope_row.
