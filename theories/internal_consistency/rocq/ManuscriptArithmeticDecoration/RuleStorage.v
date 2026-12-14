(** Complete storage and finite-table insertion for the six physical tags.
    A prior row pays at its own original child code. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticTreeCodes ArithmeticPairDeductions
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticExponentLaws ArithmeticDiscreteOrder ArithmeticNumeralDeductions ArithmeticClauseInvariant ArithmeticPairEnvelope ArithmeticCallEnvelope.
From ManuscriptArithmeticDecoration Require Import SubjectTags Storage.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.

Lemma component xs : forall i G, derives G (Le (nth i xs Zero) (codes xs)).
Proof.
  induction xs; intros [|i] G; cbn [nth codes]; try apply zero.
  - apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound.
  - eapply transitive; [apply IHxs|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound].
Defined.
Lemma slot a n : forall j i,i<n -> nth i (map a (seq j n)) Zero=a (j+i).
Proof.
 induction n; intros j [|i] I; try lia; cbn [seq map nth].
 - now rewrite Nat.add_0_r.
 - rewrite IHn by lia; f_equal; lia.
Qed.
Lemma parameter G k a i (I:i < fields k) :
 derives G (Le (a (1+i)) (middle k a)).
Proof.
  rewrite <- (slot a _ 1 i I); eapply transitive; [apply component|].
  eapply transitive; [apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|
                     apply ArithmeticAdditionCancellation.extend_right].
Defined.
Lemma child G k a i (I:i < kids k) :
 derives G (Le (a (S (fields k)+i)) (middle k a)).
Proof. rewrite <-(slot a _ (S (fields k)) i I); eapply transitive; [apply component|apply ArithmeticDigitBounds.extend_left]. Defined.

Record ready G W H c d m := state {
  present : derives G (row (ceiling W) H c d m);
  full_paid : derives G (paid c d);
  labels_paid : derives G (paid c m)
}.
Arguments state {_ _ _ _ _ _} _ _ _.
Definition previous G W H k (a:nat->term) := match k with
 | sort_case|variable_case => unit
 | product_case|application_case => (ready G W H (a 7) (a 9) (a 10) * ready G W H (a 8) (a 11) (a 12))%type
 | lambda_case => (ready G W H (a 8) (a 11) (a 12) * ready G W H (a 10) (a 13) (a 14))%type
 | conversion_case => ready G W H (a 7) (a 9) (a 10) end.
Local Ltac unpack H :=
  cbn [previous] in H; repeat match goal with
  | X : (_ * _)%type |- _ => destruct X
  | X : ready _ _ _ _ _ _ |- _ => destruct X
  end.
Local Ltac register :=
 lazymatch goal with |- derives ?G (Le (?a ?j) (middle ?k ?a)) =>
   let z := eval compute in (j-1) in
   let v := eval compute in (j-S (fields k)) in
   first [exact (parameter G k a z ltac:(cbn [fields];lia))|
          exact (child G k a v ltac:(cbn [kids];lia))]
 end.
Local Ltac steps_le := first [apply reflexive|apply successor_right; steps_le].
Local Ltac below := lazymatch goal with |- derives _ (Le _ ?x) => lazymatch x with context[middle ?k ?a] =>
  eapply transitive with (t:=middle k a);[register|steps_le] end end.
Local Ltac given :=
  first [lazymatch goal with | H : derives ?G (paid ?c ?u) |- derives ?G (paid ?limit ?u) =>
        eapply (grow G c limit u); [below|exact H] end
  |apply raw; below].
Local Ltac write_tree :=
 lazymatch goal with
 | |- derives _ (paid _ (grades _ _)) => unfold grades; write_tree
 | |- derives _ (paid _ zero_sort) => unfold zero_sort; write_tree
 | |- derives _ (paid _ (binary ?k _ _)) => apply binary_cell; [cbn [tag_number];lia|write_tree|write_tree]
 | |- derives _ (paid _ (unary ?k _)) => apply unary_cell; [cbn [tag_number];lia|write_tree]
 | |- derives _ (paid _ (nc 0)) => apply leaf with (t:=NZero);cbn [tag_number];lia
 | _ => given
 end.
Local Ltac storage k H :=
 destruct k; (unpack H; eapply grow; [apply (root_space 8);lia|
 cbn [steps data marks grades zero_sort]; write_tree]).

Definition data_paid G W H k a (old : previous G W H k a) :
 derives G (paid (node k a) (data k a)).
Proof. storage k old. Defined.
Definition mark_paid G W H k a (old : previous G W H k a) :
 derives G (paid (node k a) (marks k a)).
Proof. storage k old. Defined.

Definition carrier G W : derives G (Le W (ceiling W)).
Proof.
  eapply transitive; [apply ArithmeticAdditionCancellation.extend_right|].
  eapply transitive; [exact (raw G W W (reflexive _ _))|].
  apply ArithmeticExponentLaws.monotone,ArithmeticCallEnvelope.level_increases.
Defined.
Definition field_of_row G V H c d m i (R : derives G (row V H c d m)) :
 derives G (Le (nth i [c;d;m] Zero) V).
Proof. apply ArithmeticDiscreteOrder.reflects; exact (field_bound G H (Succ V) Tree [c;d;m] i R). Defined.

Local Ltac register_fits W C :=
  first [match goal with |- derives ?G (Le ?x _) =>
           eapply transitive with (t:=W); [|apply carrier];
           eapply transitive; [apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|exact C] end
  |lazymatch type of C with derives _ (Le (node ?k ?a) W) =>
     eapply transitive with (t:=middle k a);[register|];
     eapply transitive; [apply (root_space 0);lia|eapply transitive;[exact C|apply carrier]] end
  |match goal with H : derives ?G (row ?V ?T ?c ?d ?m) |- _ =>
    first [exact (field_of_row G V T c d m 1 H)|exact (field_of_row G V T c d m 2 H)] end].

Theorem seal G W H k a (M : derives G (SubjectTags.model (ceiling W) H))
 (C : derives G (Le (node k a) W)) (children : previous G W H k a) :
 ready G W H (node k a) (data k a) (marks k a).
Proof.
  pose proof (data_paid _ _ _ _ _ children) as D.
  pose proof (mark_paid _ _ _ _ _ children) as L.
  apply state; [|exact D|exact L].
  apply run; [exact M| | |exact (output_bound _ _ _ _ _ _ C D L)].
  - destruct k; unpack children; intro i; cbn [rule_width];
      repeat (destruct i as [|i]; [intros _;register_fits W C|]); lia.
  - destruct k; unpack children; cbn [inputs map ArithmeticClauseInvariant.formulas]; repeat
      first [apply eq_reflexivity|assumption|apply and_intro].
Defined.

Print Assumptions seal.
