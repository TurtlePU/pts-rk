(** One peeled source level pays for a raised replacement and for encoding
    the enclosing unary or binary proof constructor. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticAdditionOrder ArithmeticSuccessorDeductions
 ArithmeticCallSyntax ArithmeticPairDeductions ArithmeticCallBounds ArithmeticProductComparison ArithmeticNumeralDeductions ArithmeticSubstitutionFunctionality ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptPassCertificateCost Require Double Physical Renewal Nested.
From ManuscriptPricedJoin Require Key.
From ManuscriptPricedLift Require Profile.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptSignedSubstitution Require Replay.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation sc:=Double.score.
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation steps:=Storage.steps.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation limit:=Profile.limit.
Local Abbreviation base:=Profile.base.
Definition height r h:=steps 24(base r h).
Lemma mono G r r' h h' (l:le G r r')(v:le G h h'):le G(limit r h)(limit r' h').
Proof. apply Double.mono;do 24 apply ArithmeticSuccessorDeductions.successor_monotone;unfold base.
 eapply transitive;[apply ArithmeticAdditionOrder.left_monotone,l|].
 apply ArithmeticAdditionOrder.right_monotone,ArithmeticProductComparison.monotone;[apply reflexive|exact v].
Qed.
Lemma raised G r h:derives G(Eq(height(Succ r)h)(Succ(height r h))).
Proof. unfold height;do 24 apply successor;apply ArithmeticSuccessorDeductions.left_successor. Qed.
Lemma cut G r h:le G(Q(sc r h))(limit r h).
Proof. eapply transitive;[|apply(Double.bump 24)].
 apply Double.mono,ArithmeticAdditionOrder.right_monotone,ArithmeticProductComparison.left_monotone,
 ArithmeticNumeralDeductions.order;lia.
Qed.
Lemma shell G r h j l (size:l<=15)(pred:derives G(Eq h(Succ j))):
 le G(Q(steps l(height(Succ r)j)))(limit r h).
Proof.
 eapply right_equality;[apply symmetry;unfold Profile.limit;do 2 apply exponential;do 24 apply successor;
    apply addition_right,multiplication_right;exact pred|].
 eapply right_equality;[apply symmetry,Profile.advance|].
 assert(E:derives G(Eq(steps l(height(Succ r)j))(steps(S l)(height r j)))).
 { clear size;induction l;[apply raised|apply successor,IHl]. }
 eapply left_equality;[apply symmetry;do 2 apply exponential;exact E|].
 apply Double.mono;change (le G(steps(S l)(height r j))(steps 16(height r j))).
 apply Renewal.step_count;lia.
Qed.
Lemma room G r h j(pred:derives G(Eq h(Succ j))):le G(limit(Succ r)j)(limit r h).
Proof. exact(shell _ _ _ _ 0 ltac:(lia) pred). Qed.
Lemma same G r h:le G(limit r h)(limit(Succ r)h).
Proof. apply mono;[apply successor_right|];apply reflexive. Qed.
Lemma wrap G tag r h j x (pred:derives G(Eq h(Succ j)))(paid:le G x(limit(Succ r)j)):
 le G(unary tag x)(limit r h).
Proof.
 pose(a:=fun _ : nat=>x).
 pose(fit:=Key.paid(Key.unary_key tag(Key.field 0))G a(height(Succ r)j)(fun _=>paid)).
 eapply transitive;[exact fit|apply shell;[|exact pred]].
 destruct tag;cbv;lia.
Qed.
Lemma join G tag r h j x y (pred:derives G(Eq h(Succ j)))(l:le G x(limit(Succ r)j))(v:le G y(limit(Succ r)j)):
 le G(binary tag x y)(limit r h).
Proof.
 pose(a:=fun i=>match i with 0=>x|_=>y end).
 assert(p:forall i,le G(a i)(limit(Succ r)j)) by (intros [|i];[exact l|exact v]).
 pose(fit:=Key.paid(Key.binary_key tag(Key.field 0)(Key.field 1))G a(height(Succ r)j)p).
 eapply transitive;[exact fit|apply shell;[|exact pred]].
 destruct tag;cbv;lia.
Qed.

Definition charges G i (a:env) j:Type:=let b:=Q j in match i with
 |EquationProgram.contract=>unit
 |EquationProgram.left _=>(le G(a 1)b*le G(a 4)b)%type
 |EquationProgram.right _|EquationProgram.trans=>(le G(a 1)b*le G(a 2)b)%type
 |_=>le G(a 1)b end.
Lemma peel G i (a:env) h Z (bound:le G(Write.component i a 1)(Q h))
 (go:forall J f,TypingViews.moves G J f->forall j,derives J(Eq(rn f h)(Succ j))->
   charges J i(mapped(rn f)a)j->derives J(rename_formula f Z)):derives G Z.
Proof.
 destruct i; cbn [Write.component EquationProgram.fields nth]in bound.
 all:eapply(Nested.peel _ _ _ _ _ bound);intros J f m j pred _ payload;apply(go J f m j pred);try exact tt;try exact payload.
 all:rewrite ArithmeticCallSyntax.pair_rename in payload;split;
  [exact(transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticPairDeductions.left_bound _ _ _)) payload)
  |exact(transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticPairDeductions.right_bound _ _ _)) payload)].
Qed.
