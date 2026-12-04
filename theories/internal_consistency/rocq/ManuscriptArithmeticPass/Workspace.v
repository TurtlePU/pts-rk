(** Numerical headroom for any one instantiated instruction, including
    the full tuple encoding. These bounds do not inspect pass rows. *)
From Stdlib Require Import List Lia Arith.Compare_dec.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticTermTowerBounds ArithmeticOrderDeductions ArithmeticEquality ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticTypedVariable ArithmeticContextInsertionSyntax ArithmeticCallSyntax ArithmeticLocalAssignments
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticScopeCarrier ArithmeticRawSubstitutionModelSyntax ArithmeticDiscreteOrder
 ArithmeticGroundClauseConstruction ArithmeticLogicalDeductions ArithmeticHornInstanceSyntax ArithmeticScopeConstructors
 ArithmeticTermTowerBounds ArithmeticBinaryConstructors ArithmeticModelCarrier ArithmeticClauseInvariant.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticPass Require Import DegreeProgram PassRows RawViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation env:=(nat->term).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition price b := it 256 b.
Definition middle b := Add (Succ b) (ArithmeticRawSubstitutionModelSyntax.target b).
Definition next b := Add (price (middle b)) (ArithmeticScopeCarrier.scope_limit (middle b)).
Definition small G (a:env) B := forall i, derives G(Le (a i) B).
Lemma middle_ren b f : rename_term f (middle b)=middle (rename_term f b).
Proof. unfold middle;cbn [rename_term];rewrite ArithmeticRawSubstitutionModelSyntax.target_rename;reflexivity. Qed.
Lemma next_ren b f : rename_term f (next b)=next (rename_term f b).
Proof. unfold next,price;cbn [rename_term];rewrite ArithmeticTermTowerBounds.iterate_rename,
 ArithmeticScopeCarrier.scope_limit_rename,!middle_ren;reflexivity. Qed.
Lemma next_sub b f : subst_term f (next b)=next (subst_term f b).
Proof. unfold next,price,middle;cbn [subst_term];rewrite ArithmeticTermTowerBounds.iterate_subst,
 ArithmeticScopeCarrier.scope_limit_subst;cbn [subst_term];rewrite ArithmeticRawSubstitutionModelSyntax.target_subst;reflexivity. Qed.
Definition successor_room_at G b:derives G(Le (Succ b) (middle b)):=ArithmeticAdditionCancellation.extend_right _ _ _.
Definition raw_room G b:derives G(Le (ArithmeticRawSubstitutionModelSyntax.target b) (middle b)):=
 ArithmeticDigitBounds.extend_left _ _ _.
Definition priced G b:derives G(Le (price (middle b)) (next b)):=ArithmeticAdditionCancellation.extend_right _ _ _.
Definition scoped_room G b:derives G(Le (ArithmeticScopeCarrier.scope_limit (middle b)) (next b)):=
 ArithmeticDigitBounds.extend_left _ _ _.
Definition pay G t a B (h:ArithmeticTermTowerBounds.height t<=256) (b:small G a B):
 derives G(Le (subst_term a t) (price B)).
Proof. eapply transitive;[apply ArithmeticTermTowerBounds.expression_bound,b|
 apply ArithmeticTermTowerBounds.height_monotone,h]. Qed.
Lemma head_height k : ArithmeticTermTowerBounds.height (invoke (operation k) (project Var k))<=256.
Proof. destruct k;repeat match goal with q:shape |- _=>destruct q|q:outcome |- _=>destruct q end;vm_compute;lia. Qed.
Lemma head_act k a : subst_term a (invoke (operation k) (project Var k))=invoke (operation k) (project a k).
Proof. rewrite ArithmeticCallSyntax.invoke_subst;destruct k;
 repeat match goal with q:shape |- _=>destruct q|q:outcome |- _=>destruct q end;
 cbn [map operation project form stay pass_args link_args];unfold SubjectTags.grades;
 repeat first [rewrite ArithmeticContextInsertionSyntax.binary_subst|rewrite ArithmeticTypedVariable.unary_subst|
 progress cbn [subst_term]];reflexivity. Qed.
Lemma head_price G B k a (F:small G a B):derives G(Le (invoke (operation k) (project a k)) (price B)).
Proof. rewrite <-head_act;apply pay;[apply head_height|exact F]. Qed.
Definition fits G B V := derives G(Le (price B) V).
Definition build G V W U H B k a (ok:valid k)(M:derives G(table V W U H))
 (F:small G a B)(space:fits G B V)(I:derives G(facts H (Succ V) (inner k a)))
 (O:derives G(facts U (Succ W) (original k a)))(C:derives G(condition k a)) :=
 install G V W U H k a ok M
 (fun i _=>transitive _ _ _ _ (F i) (transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G B) space))
 (transitive _ _ _ _ (head_price G B k a F) space) I O C.

Lemma scope_price G B n q x y (N:derives G(Le n B))(X:derives G(Le x B))(Y:derives G(Le y B)):
 derives G(Le (invoke Scope [n;form q x y]) (price B)).
Proof.
 pose (a:=fun i=>nth i [n;x;y] Zero).
 pose proof (pay G (invoke Scope [Var 0;form q (Var 1) (Var 2)]) a B
   ltac:(destruct q;vm_compute;lia) ltac:(intros [|[|[|i]]];first [exact N|exact X|exact Y|destruct i;apply zero])) as P.
 rewrite ArithmeticCallSyntax.invoke_subst in P;destruct q;
   cbn [map form] in P;rewrite ?ArithmeticContextInsertionSyntax.binary_subst,?ArithmeticTypedVariable.unary_subst in P;exact P.
Qed.
Definition field G B T op xs i (h:derives G(fact T (Succ B) op xs)) :=
 ArithmeticDiscreteOrder.reflects G (nth i xs Zero) B (field_bound G T (Succ B) op xs i h).
