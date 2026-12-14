(** Nonfiring certificate reconstruction uses the same invariant as a hit.
    A raw field may be inserted repeatedly, and independent proof fields
    may be charged to any physical slot of the original node. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticAdditionOrder ArithmeticAdditionAssociativity ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticNumeralDeductions ArithmeticNumeralExponent ArithmeticMultiplicationLaws ArithmeticMultiplicationOrder ArithmeticProductComparison
 ArithmeticExponentLaws ArithmeticPairDeductions ArithmeticSuccessorDeductions ArithmeticTreeCodes ArithmeticCallBounds.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassCertificateCost Require Import Physical Double Composition.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation Q:=Double.ceiling. Local Abbreviation steps:=Storage.steps.
Local Abbreviation node:=TypingProgram.node.
Lemma weight_mono G B x y (H:derives G(Le x y)):derives G(Le(weight B x)(weight B y)).
Proof. apply ArithmeticMultiplicationOrder.right_monotone,ArithmeticSuccessorDeductions.successor_monotone,H. Qed.
Lemma eight G B:derives G(Le(numeral 8)(factor B)).
Proof. apply ArithmeticAdditionCancellation.extend_right. Qed.
Lemma tag_size G B x k:derives G(ticket B x(atom k)).
Proof. eapply transitive with(t:=numeral 32);[change(derives G(Le(numeral(tag_number k))(numeral 32)));apply ArithmeticNumeralDeductions.order;pose proof(tag_bound k);lia|].
 eapply transitive;[exact(Double.tiny G Zero)|]. apply Double.mono.
 eapply transitive with(t:=numeral 8);[change(derives G(Le(numeral 3)(numeral 8)));apply ArithmeticNumeralDeductions.order;lia|].
 eapply transitive;[apply eight|]. unfold weight;eapply left_equality;[apply ArithmeticMultiplicationLaws.one_right|].
 apply ArithmeticMultiplicationOrder.right_monotone,ArithmeticSuccessorDeductions.successor_monotone,zero. Qed.
Lemma steps_join n m x:steps n(steps m x)=steps(n+m)x.
Proof. induction n;cbn [steps Nat.add];congruence. Qed.
Lemma list_price G B x ys (P:forall i y,nth_error ys i=Some y->derives G(ticket B x y)):
 derives G(Le(codes ys)(Q(steps(7*length ys)(weight B x)))).
Proof. induction ys as [|y ys ih];[apply tag_size|].
 replace (7*length(y::ys)) with (7+(7*length ys)) by (cbn [length];lia).
 rewrite <-steps_join;apply Double.join.
 - eapply transitive;[exact(P 0 y eq_refl)|apply Double.bump].
 - apply ih;intros i v;exact(P(S i)v). Qed.
Lemma slack G B x:derives G(Le(steps 63(weight B x))(weight B(steps 8 x))).
Proof.
 eapply left_equality;[exact(Double.append 63 G(weight B x))|].
 eapply right_equality with(t:=Add(weight B x)(Mul(factor B)(numeral 8))).
 - unfold weight;eapply transitivity;[apply symmetry,ArithmeticMultiplicationLaws.distribute_right|].
   apply multiplication_right;exact(Double.append 8 G(Succ x)).
 - apply ArithmeticAdditionOrder.right_monotone;eapply transitive with(t:=Mul(numeral 8)(numeral 8)).
   + eapply right_equality;[apply symmetry;exact(ArithmeticNumeralDeductions.multiply 8 8 G)|apply ArithmeticNumeralDeductions.order;lia].
   + apply ArithmeticProductComparison.left_monotone,eight. Qed.
Lemma step_count G i j x (H:i<=j):derives G(Le(steps i x)(steps j x)).
Proof. revert i H;induction j as [|j ih];intros [|i] H;try lia.
 - apply reflexive.
 - apply Physical.steps_grow.
 - apply ArithmeticSuccessorDeductions.successor_monotone,ih;lia. Qed.
Theorem rebuild G B t xs u ys (small:length ys<=8)
 (P:forall j y,nth_error ys j=Some y->derives G(ticket B(mass xs)y)):
 derives G(ticket B(node t xs)(node u ys)).
Proof.
 pose(e:=weight B(mass xs)).
 pose(ls:=list_price _ _ _ _ P).
 pose(ty:=transitive _ _ _ _(tag_size G B(mass xs)u)(Double.bump(7*length ys) G e)).
 pose(both:=Double.join G (steps(7*length ys)e)(atom u)(codes ys)ty ls).
 eapply transitive;[exact both|apply Double.mono]. rewrite steps_join.
 eapply transitive;[apply step_count with(j:=63);lia|].
 eapply transitive;[apply slack|apply weight_mono].
 eapply transitive;[|exact(Storage.pair_space 8 ltac:(lia) G(atom t)(codes xs))].
 apply Physical.steps_mono;eapply transitive;[apply Physical.mass_le|apply ArithmeticDigitBounds.extend_left].
Qed.
Lemma field G B xs i x y(H:nth_error xs i=Some x)(bill:derives G(ticket B x y)):derives G(ticket B(mass xs)y).
Proof. eapply transitive;[exact bill|apply Double.mono,weight_mono;exact(Physical.field_le _ _ _ _ H)]. Qed.
Theorem conversion G B A T p e A' T' p' e' (a:derives G(Le A' B))(t:derives G(Le T' B))
 (child:derives G(ticket B p p'))(signed:derives G(ticket B e e')):
 derives G(ticket B(node CConversion[A;T;p;e])(node CConversion[A';T';p';e'])).
Proof. apply rebuild;[cbn;lia|]. intros [|[|[|[|i]]]] y item;cbn in item;try(destruct i;discriminate);injection item as <-.
 - eapply transitive;[exact a|apply Composition.raw].
 - eapply transitive;[exact t|apply Composition.raw].
 - exact(field G B [A;T;p;e] 2 p p' eq_refl child).
 - exact(field G B [A;T;p;e] 3 e e' eq_refl signed).
Qed.
Print Assumptions rebuild.
Print Assumptions conversion.
