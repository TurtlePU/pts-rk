(** Inspect the actual post-child pass instruction. A well-marked processed
    lambda which stayed at degree k+1 has rank at most k whenever its
    input head cap was k+1. No contractum or substitution row is required. *)
From Stdlib Require Import List Lia.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptArithmeticPass Require Import DegreeProgram PassRows LinkFunction GradeDispatch.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticSourceModelWitnesses
 ArithmeticOrderDeductions ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticFactTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Definition numbers W R ca cb i j r:=And(fact R(Succ W)Natural[ca;i])
 (And(fact R(Succ W)Natural[cb;j])(fact R(Succ W)Maximum[Succ i;j;r])).
Lemma numbers_ren W R ca cb i j r f:rename_formula f(numbers W R ca cb i j r)=
 numbers(rn f W)(rn f R)(rn f ca)(rn f cb)(rn f i)(rn f j)(rn f r).
Proof. unfold numbers;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Definition registers d A b ca cb h u v i j r n:=nth n[d;A;b;ca;cb;h;u;v;i;j;r]Zero.
Lemma decoded G W R d A b ca cb h u v i j r (nums:derives G(numbers W R ca cb i j r)):
 outcome_rows G R(Succ W)(original(compare below)(registers d A b ca cb h u v i j r)).
Proof. intros [|[|[|n]]] op ys E;cbn [original nth_error List.app] in E;
 try (destruct n;discriminate);inversion E;subst;first [exact(and_left _ _ _ nums)|
 exact(and_left _ _ _ (and_right _ _ _ nums))|exact(and_right _ _ _(and_right _ _ _ nums))]. Qed.
Theorem lower G V H W R k A b ca cb h u v x y i j r
 (M:derives G(table V W R H))(raw:derives G(model W R(Succ W)))
 (num:derives G(numbers W R ca cb i j r))(upper:derives G(Le r(Succ k)))
 (linkrow:derives G(link V H (Succ k)(binary TLam A b)(binary TLam(SubjectTags.grades ca cb)h) u v x y Zero)):
 derives G(Le r k).
Proof.
 eapply(PassRows.inspect _ _ _ _ _ Children _ _ M linkrow).
 intros ins ok op J f a mv F C I O.
 pose(t:=registers (Succ(rn f k))(rn f A)(rn f b)(rn f ca)(rn f cb)(rn f h)
 (rn f u)(rn f v)(rn f i)(rn f j)(rn f r)).
 assert(same:matching J 5(project a ins)(project t(compare below))).
 { intros [|[|[|[|[|p]]]]] lim;try lia;[exact(F 0)| | |exact(F 3)|exact(F 4)].
   - pose proof(F 1)as h1;cbn [link_args nth] in h1;rewrite ArithmeticBinaryConstructors.binary_rename in h1;exact h1.
   - pose proof(F 2)as h2;cbn [link_args nth] in h2;rewrite ArithmeticBinaryConstructors.binary_rename,GradeDispatch.tag_ren in h2;exact h2. }
 pose(good:=valid_permitted _ ok). destruct ins as [q|p q| | |q|q|q|q|q|choice];try discriminate.
 - apply false_elim;exact(different J q lambda _ _ _ _ good (same 1 ltac:(lia))).
 - apply false_elim;exact(different J q lambda _ _ _ _ good (same 2 ltac:(lia))).
 - apply false_elim;exact(different J q app _ _ _ _ good(ArithmeticBinaryConstructors.binary_first _ TLam _ _ _ _ (same 2 ltac:(lia)))).
 - apply false_elim;pose(tag:=ArithmeticBinaryConstructors.binary_first _ TLam _ _ _ _ (same 2 ltac:(lia))).
   exact(different J q universe _ _ _ Zero good(ArithmeticBinaryConstructors.binary_first _ TApp _ _ _ _ tag)).
 - apply false_elim;pose(tag:=ArithmeticBinaryConstructors.binary_first _ TLam _ _ _ _ (same 2 ltac:(lia))).
   exact(different J q universe _ _ _ Zero good(ArithmeticBinaryConstructors.binary_second _ TApp _ _ _ _ tag)).
 - pose proof(mv _ raw)as service;rewrite model_rename in service.
   pose proof(mv _ num)as nums;rewrite numbers_ren in nums.
   pose proof(rank_agrees J _ _ a t choice below service same O (decoded _ _ _ _ _ _ _ _ _ _ _ _ _ _ nums))as rank.
   assert(deg:derives J(Eq(a 0)(Succ(rn f k))))by(destruct choice;exact(same 0 ltac:(lia))).
   destruct choice.
   + apply ArithmeticDiscreteOrder.reflects;eapply left_equality;[apply successor;exact rank|eapply right_equality;[exact deg|exact C]].
   + apply false_elim;exact(imp_elim _ _ _ (arithmetic J _ (successor_nonzero Zero))(F 7)).
   + apply false_elim;eapply imp_elim;[apply ArithmeticDiscreteOrder.successor_impossible|].
     eapply transitive;[eapply left_equality;[apply successor;exact deg|exact C]|].
     eapply left_equality;[apply symmetry;exact rank|exact(mv _ upper)].
Qed.
Print Assumptions lower.
