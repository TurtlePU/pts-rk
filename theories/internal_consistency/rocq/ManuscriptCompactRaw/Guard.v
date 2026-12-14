(** Recover the literal original-clause vector for a selected typing head.
    Field bounds are read from its seven words and the stored certificate. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticExponentLaws
 ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticPairDeductions.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptOperandWeakening Require Install.
From ManuscriptProbeTelescope Require WeakRows.
From ManuscriptCompactRaw Require Numbers Typed.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it := ArithmeticTermTowerBounds.iterate.
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).

Local Lemma smaller k G b U (h:k<=188)(room:derives G(Le(it 188 b)U)):
 derives G(Le(it k b)U).
Proof. exact(transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone _ _ h G b)room). Qed.
Local Lemma slot G b k xs i (index:i<length xs)(fit:derives G(Le(node k xs)b)):
 derives G(Le(nth i xs Zero)b).
Proof. exact(transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _(child_code G k xs i index))fit). Qed.
Local Lemma sort_field G i b (fit:derives G(Le(sort i)b)):derives G(Le i b).
Proof. exact(transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _(ArithmeticPairDeductions.right_bound G(atom TSort)i))fit). Qed.
Local Lemma empty G R m:premises G R m [].
Proof. intros [] o ys;discriminate. Qed.
Local Lemma cons G R m o ys tl (hd:derives G(fact R m o ys))(more:premises G R m tl):
 premises G R m ((o,ys)::tl).
Proof. intros [|i] p xs h;[injection h as <- <-;exact hd|exact(more i _ _ h)]. Qed.

Local Lemma ranks G W R U P b ca cb i j r
 (raw:derives G(model W R(Succ W)))(dst:derives G(model U P(Succ U)))
 (room:derives G(Le(it 188 b)U))(a:derives G(Le ca b))(c:derives G(Le cb b))
 (ni:derives G(row W R Natural[ca;i]))(nj:derives G(row W R Natural[cb;j]))
 (mx:derives G(row W R Maximum[Succ i;j;r])):derives G(row U P Maximum[Succ i;j;r]).
Proof.
 pose(ib:=transitive _ _ _ _(Numbers.decoded _ _ _ _ _ raw ni)a).
 pose(jb:=transitive _ _ _ _(Numbers.decoded _ _ _ _ _ raw nj)c).
 apply(Numbers.maximum _ _ _ _ _ (it 1 b) _ _ _ raw dst).
 - rewrite <-ArithmeticTermTowerBounds.iterate_add;apply smaller;[lia|exact room].
 - exact(transitive _ _ _ _(ArithmeticSuccessorDeductions.successor_monotone _ _ _ ib)(ArithmeticExponentLaws.lower G b)).
 - exact(transitive _ _ _ _ jb(ArithmeticTermTowerBounds.increasing 1 G b)).
 - exact mx.
Qed.

Theorem originals G V H W R U P b k a (kind:In k types)
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))
 (dst:derives G(model U P(Succ U)))(room:derives G(Le(it 188 b)U))
 (head:Install.fit G b(WeakRows.head k a))(kids:premises G H(Succ V)(recursive_rows k a))
 (old:premises G R(Succ W)(original k a)):premises G P(Succ U)(original k a).
Proof.
 destruct k;cbn in kind;try solve[exfalso;clear -kind;intuition discriminate].
 all: pose(fields:=Install.at_field _ _ _ head);pose(key:=fields 3);
  cbn [WeakRows.head head_row TypingProgram.typing snd nth] in key;
  lazymatch type of key with derives _ (Le(node ?tag ?xs)_) =>
   pose(stored:=fun i h=>slot G b tag xs i h key) end.
 all: pose(num:=Numbers.natural G W R U P b);
  pose(fee:=smaller 64 G b U ltac:(lia)room).
 all: repeat refine(cons _ _ _ _ _ _ _ _);try apply empty.
 all: first
  [exact(num _ _ raw dst fee(stored 0 ltac:(cbn;lia))(old 0 _ _ eq_refl))
  |exact(num _ _ raw dst fee(stored 1 ltac:(cbn;lia))(old 1 _ _ eq_refl))
  |exact(num _ _ raw dst fee(sort_field _ _ _ (fields 5))(old 3 _ _ eq_refl))
  |exact(ranks _ _ _ _ _ b _ _ _ _ _ raw dst room(stored 0 ltac:(cbn;lia))(stored 1 ltac:(cbn;lia))
    (old 0 _ _ eq_refl)(old 1 _ _ eq_refl)(old 2 _ _ eq_refl))
  |exact(Typed.lookup _ _ _ _ _ _ _ b _ _ _ _ _ raw six dst room (fields 0)(fields 1)
    (kids 0 _ _ eq_refl)(old 1 _ _ eq_refl))
  |exact(Typed.substitute G V H W R U P b (a 0)(a 1)(a 2)(a 9)(a 7)(a 3)(a 4)(a 5)(a 6)(a 13)(a 10)(a 8)(a 11)(a 14) raw six dst
    (smaller 153 G b U ltac:(lia)room)(fields 0)(stored 3 ltac:(cbn;lia))(stored 5 ltac:(cbn;lia))
    (kids 0 _ _ eq_refl)(kids 1 _ _ eq_refl)(old 3 _ _ eq_refl))].
Qed.
Print Assumptions originals.
