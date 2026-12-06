(** Finite syntax templates for the literal five-field Church selector.
    Each pair is charged to its larger field. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticPairDeductions
 ArithmeticNumeralDeductions ArithmeticSuccessorDeductions ArithmeticMultiplicationOrder ArithmeticMultiplicationLaws ArithmeticProductComparison.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassCertificateCost Require Double Physical.
Import ListNotations StructuralCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes
 ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation level:=Storage.steps.
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition height h:=Mul(numeral 256)(Succ h).
Lemma height_ren h f:rename_term f(height h)=height(rename_term f h).
Proof. reflexivity. Qed.
Lemma levels G i j d(i_le_j:i<=j):le G(level i d)(level j d).
Proof.
 revert i i_le_j;induction j;intros [|i] h;try lia;try apply reflexive.
 - apply Physical.steps_grow.
 - apply ArithmeticSuccessorDeductions.successor_monotone,IHj;lia.
Qed.
Lemma below G h:le G h(height h).
Proof. eapply transitive;[apply successor_right,reflexive|]. eapply left_equality;
 [eapply transitivity;[apply ArithmeticMultiplicationLaws.commutative|apply ArithmeticMultiplicationLaws.one_right]|].
 apply ArithmeticProductComparison.left_monotone;exact(ArithmeticNumeralDeductions.order 256 1 ltac:(lia) G).
Qed.
Lemma pays G d k (cost:k<=256):le G(Q(level k(height d)))(Q(height(Succ d))).
Proof.
 apply Double.mono;eapply right_equality with(t:=level 256(height d)).
 - apply symmetry;eapply transitivity;[apply arithmetic,multiplication_successor|apply Double.append].
 - apply levels,cost.
Qed.
Inductive field:=slot(i:nat)|tagged(t:tag)|cell(x y:field).
Fixpoint value x (e:nat->term):=match x with slot i=>e i|tagged t=>atom t|cell a b=>pair_term(value a e)(value b e)end.
Fixpoint cost (prices:nat->nat)x:=match x with slot i=>prices i|tagged _=>3|cell a b=>7+Nat.max(cost prices a)(cost prices b)end.
Definition unary0 t x:=cell(tagged t)x.
Definition binary0 t x y:=unary0 t(cell x y).
Fixpoint literal0 (c:code):=match c with StructuralCodes.Atom t=>tagged t|Pair a b=>cell(literal0 a)(literal0 b)end.
Definition sort0 x:=unary0 TSort x.
Definition nat0 j:=literal0(encode_nat j).
Definition dummy0:=sort0(nat0 2).
Definition app0:=binary0 TApp.
Definition lam0:=binary0 TLam.
Definition tuple0 a b c x y:=lam0 dummy0(app0(app0(app0(app0(app0(unary0 TVar(nat0 0))a)b)c)x)y).
Definition universe0:=tuple0(sort0(nat0 1))(sort0(slot 0))(sort0(nat0 3))dummy0 dummy0.
Definition pi0:=tuple0(sort0(nat0 0))(sort0(slot 0))(sort0(slot 1))(slot 2)(slot 3).
Definition abs0:=lam0 dummy0(slot 0).
Lemma bound G prices x e d (room:forall i,le G(e i)(Q(level(prices i)d))):le G(value x e)(Q(level(cost prices x)d)).
Proof.
 induction x as [i|t|x ih y jh];[apply room| |].
 - eapply transitive;[|apply Double.tiny]. apply ArithmeticNumeralDeductions.order;pose proof(tag_bound t);lia.
 - simpl cost;apply Double.join;
 [eapply transitive;[exact ih|apply Double.mono,levels,Nat.le_max_l]|
 eapply transitive;[exact jh|apply Double.mono,levels,Nat.le_max_r]].
Qed.
Lemma weaken G h k j t (lt:k<=j)(b:le G t(Q(level k h))):le G t(Q(level j h)).
Proof. eapply transitive;[exact b|apply Double.mono,levels,lt]. Qed.
Lemma all_fields G d prices x e (fit:forall i,le G(e i)(Q(level(prices i)(height d)))) (small:cost prices x<=256):
 le G(value x e)(Q(height(Succ d))).
Proof. eapply transitive;[exact(bound G prices x e (height d) fit)|apply pays,small]. Qed.
Print Assumptions all_fields.
