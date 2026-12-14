(** Introduction on the seven original fields of the faithful telescope. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning
 ArithmeticBinaryConstructors ArithmeticCallArguments ArithmeticSourceModelWitnesses ArithmeticBoundedQuantifierBlocks.
From ManuscriptArithmeticDecoration Require TagPackets.
From ManuscriptArithmeticTyping Require HeadFacts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation row Q R op xs:=(fact R(Succ Q)op xs).
Local Abbreviation ext:=(binary GExtend).

Lemma formed_ren Q R H d C T k c A h g f:
 rename_formula f(Faithful.formed Q R H d C T k c A h g)=
 Faithful.formed(rn f Q)(rn f R)(rn f H)(rn f d)(rn f C)(rn f T)(rn f k)(rn f c)(rn f A)(rn f h)(rn f g).
Proof.
 unfold Faithful.formed;cbn [rename_formula];rewrite !fact_rename,TagPackets.formula_ren;
 cbn [map rename_term];rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename;reflexivity.
Qed.
Lemma input_ren Q R H d C p f:rename_formula f(Faithful.input Q R H d C p)=
 Faithful.input(rn f Q)(rn f R)(rn f H)(rn f d)(rn f C)(act f p).
Proof. unfold Faithful.input;cbn [rename_formula];rewrite fact_rename,formed_ren;reflexivity. Qed.
Lemma output_ren W P V K D E i A g f:rename_formula f(Faithful.output W P V K D E i A g)=
 Faithful.output(rn f W)(rn f P)(rn f V)(rn f K)(rn f D)(rn f E)(rn f i)(rn f A)(rn f g).
Proof. unfold Faithful.output,HeadFacts.lookup;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma same_index G W P V K D E i j A g (eq:derives G(Eq i j))(out:derives G(Faithful.output W P V K D E i A g)):
 derives G(Faithful.output W P V K D E j A g).
Proof.
 apply and_intro.
 - exact(ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)eq(eq_reflexivity _ _)(and_left _ _ _ out)).
 - exact(ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)eq(eq_reflexivity _ _)(and_right _ _ _ out)).
Qed.
Definition fits G Q (p:env):=forall i,i<7->derives G(Le(p i)(Faithful.cap Q)).
Lemma paid G Q R H d C p(offered:derives G(Faithful.input Q R H d C p)):fits G Q p.
Proof.
 pose(hit:=and_left _ _ _ offered);pose(formed:=and_right _ _ _ offered).
 pose(num:=and_left _ _ _(and_right _ _ _ formed));pose(tags:=and_left _ _ _(and_right _ _ _(and_right _ _ _ formed))).
 pose(lo:=ArithmeticAdditionCancellation.extend_right G Q(Storage.ceiling Q)).
 pose(hi:=ArithmeticDigitBounds.extend_left G Q(Storage.ceiling Q)).
 intros [|[|[|[|[|[|[|i]]]]]]] lim;try lia;
  first[exact(ArithmeticOrderDeductions.transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 hit)lo)|
   exact(ArithmeticOrderDeductions.transitive _ _ _ _ (Payment.within _ _ _ _ _ 2 hit)lo)|
   exact(ArithmeticOrderDeductions.transitive _ _ _ _ (Payment.within _ _ _ _ _ 0 num)lo)|
   exact(ArithmeticOrderDeductions.transitive _ _ _ _ (Payment.within _ _ _ _ _ 0(and_left _ _ _ formed))lo)|
   exact(ArithmeticOrderDeductions.transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 tags)hi)|
   exact(ArithmeticOrderDeductions.transitive _ _ _ _ (Payment.within _ _ _ _ _ 2 tags)hi)|
   exact(ArithmeticOrderDeductions.transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 num)lo)].
Qed.

Theorem put G Q R H W P V K d C D E
 (write:forall J f,mv G J f->forall p,fits J(rn f Q)p->
  derives J(Faithful.input(rn f Q)(rn f R)(rn f H)(rn f d)(rn f C)p)->
  derives J(Faithful.output(rn f W)(rn f P)(rn f V)(rn f K)(rn f D)(rn f E)(p 0)(p 4)(p 6))):
 derives G(Faithful.faithful Q R H W P V K d C D E).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?A::?J) _ =>
  pose(m:=ArithmeticSourceModelWitnesses.under_block 7 G(Faithful.cap Q)A);
  exact(write _ _ m Var (paid _ _ _ _ _ _ _ (here J A))(here J A))
 end.
Qed.
Print Assumptions put.
