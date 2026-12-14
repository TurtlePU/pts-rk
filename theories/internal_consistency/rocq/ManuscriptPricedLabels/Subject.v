(** A typing certificate writes the subject fields of its principal rule.
    Conversion copies its physical child's subject, with no numerical charge. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFusedSymbolicVectorClock
 ArithmeticCallBounds ArithmeticPairDeductions.
From ManuscriptArithmeticDecoration Require RuleStorage Storage.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptPricedErasure Require Price.
From ManuscriptPricedLabels Require Budget.
Import ListNotations StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Definition height:=Storage.steps 64.
Definition condition h c s:=Imp(Le c(Q h))(Le s(Q(height h))).
Definition invariant:=condition (Var 11)(Var 0)(Var 4).
Lemma matrix p x:ArithmeticFusedSymbolicVectorClock.value 7 invariant p x=condition(p 4)(x 0)(x 4).
Proof. reflexivity. Qed.
Lemma slot G tag xs h i (size:le G(node tag xs)(Q h)):le G(Budget.regs xs i)(Q h).
Proof. eapply transitive;[apply RuleStorage.component|];eapply transitive;
 [apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact size]. Qed.
Lemma literal G tag xs h shape (size:le G(node tag xs)(Q h))(fit:Price.cost Budget.free shape<=64):
 le G(Price.value shape(Budget.regs xs))(Q(height h)).
Proof. apply(Budget.make G h shape xs (fun i=>slot _ _ _ _ i size)fit). Qed.
Definition product:=Price.binary0 TPi
 (Price.app0(Price.app0(Price.sort0(Price.slot 0))(Price.sort0(Price.slot 1)))(Price.slot 2))(Price.slot 3).
Lemma cases:TypingInduction.handles invariant (Eq Zero Zero).
Proof.
 intros G p a x k member M _ _ _ F _ _ I. rewrite matrix;apply imp_intro.
 pose proof(under G (Le(x 0)(Q(p 4))) _ (F 3))as C;pose proof(under G (Le(x 0)(Q(p 4))) _ (F 4))as S0.
 pose proof(left_equality _ _ _ _ (symmetry _ _ _ C)(here G(Le(x 0)(Q(p 4)))))as size.
 eapply left_equality;[exact S0|];destruct k;cbn in member;try solve[exfalso;clear -member;intuition discriminate].
 all:cbn [head_row typing snd nth] in size|-*.
 - exact(literal _ _ _ _ (Price.sort0(Price.slot 0))size ltac:(vm_compute;lia)).
 - exact(literal _ _ _ _ (Price.unary0 TVar(Price.slot 0))size ltac:(vm_compute;lia)).
 - exact(literal _ _ _ _ product size ltac:(vm_compute;lia)).
 - exact(literal _ _ _ _ (Price.lam0(Price.slot 2)(Price.slot 3))size ltac:(vm_compute;lia)).
 - exact(literal _ _ _ _ (Price.app0(Price.slot 4)(Price.slot 5))size ltac:(vm_compute;lia)).
 - pose proof(I 0 _ eq_refl)as child;rewrite matrix in child.
   exact(imp_elim _ _ _ (under _ _ _ child)(slot _ _ _ _ 2 size)).
Qed.
Theorem bound G V R W H n D E c s T g h (M:derives G(TypingProgram.model V R(Succ W)H))
 (J:derives G(typed V H n D E c s T g))(size:le G c(Q h)):le G s(Q(height h)).
Proof.
 pose(p:=fun j=>nth j[V;H;R;W;h]Zero). pose(x:=fun j=>nth j[c;n;D;E;s;T;g]Zero).
 pose proof(TypingInduction.over_typing invariant (Eq Zero Zero) ltac:(apply bounded_imp;constructor)
  cases G p x M(eq_reflexivity _ _)J)as out;rewrite matrix in out;exact(imp_elim _ _ _ out size).
Qed.
Print Assumptions bound.
