(** The local registers of an accepted six-rule clause include erasures
    absent from its head. Read them from the recovered physical premises. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerProgram ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticPairDeductions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows TypingViews GradeInduction.
From ManuscriptArithmeticEquations Require EquationRows EquationProgram.
From ManuscriptProbeTelescope Require WeakRows.
From ManuscriptOperandWeakening Require Install.
From ManuscriptErasureLifting Require Numbers.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Lemma joined G H n qs (ds:premises G H n qs):derives G(EquationRows.rows H n qs).
Proof.
 induction qs as [|[o xs] tl IH];[apply eq_reflexivity|].
 apply and_intro;[exact(ds 0 _ _ eq_refl)|apply IH;intros i q l hit;exact(ds(S i)q l hit)].
Qed.
Lemma slot G b k xs i (index:i<length xs)(fit:derives G(Le(node k xs)b)):derives G(Le(nth i xs Zero)b).
Proof. exact(transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _(child_code G k xs i index))fit). Qed.
Lemma sort_field G i b (fit:derives G(Le(sort i)b)):derives G(Le i b).
Proof. exact(transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _(ArithmeticPairDeductions.right_bound G(atom TSort)i))fit). Qed.
Lemma registers G X L U P k a (kind:In k types)(raw:derives G(model U P(Succ U)))
 (head:Install.fit G X(WeakRows.head k a))(kids:premises G L(Succ X)(recursive_rows k a))
 (orig:premises G P(Succ U)(original k a)):forall j,j<arity k->derives G(Le(a j)X).
Proof.
 destruct k;cbn in kind;try solve[exfalso;clear -kind;intuition discriminate].
 all: let fc:=fresh "fields" in pose(fc:=Install.at_field _ _ _ head);
  let key:=fresh "proof_key" in pose(key:=fc 3);
  cbn [WeakRows.head head_row TypingProgram.typing snd nth] in key;
  lazymatch type of key with derives _ (Le(node ?tag ?xs)_) =>
   let a0:=fresh "stored" in pose(a0:=fun i h=>slot G X tag xs i h key) end.
 all: let f:=fresh "physical" in pose(f:=fun idx op ys hit i=>Workspace.field _ _ _ _ _ i(kids idx op ys hit));
  let n:=fresh "natural" in pose(n:=fun idx code val (hit:nth_error _ idx=Some(Natural,[code;val]))
    (h:derives G(Le code X))=>transitive _ _ _ _(Numbers.value G U P code val raw(orig idx _ _ hit))h).
 all: intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|j]]]]]]]]]]]]]]] h;cbn [arity] in h;try lia.
 all: first [exact(fields 0)|exact(fields 1)|exact(fields 2)|exact(fields 4)|exact(fields 5)|exact(fields 6)
   |exact(stored 0 ltac:(cbn;lia))|exact(stored 1 ltac:(cbn;lia))|exact(stored 2 ltac:(cbn;lia))
   |exact(stored 3 ltac:(cbn;lia))|exact(stored 4 ltac:(cbn;lia))|exact(stored 5 ltac:(cbn;lia))
   |exact(stored 6 ltac:(cbn;lia))|exact(stored 7 ltac:(cbn;lia))
   |exact(sort_field _ _ _ (fields 5))
   |exact(physical 0 _ _ eq_refl 6)|exact(physical 1 _ _ eq_refl 1)|exact(physical 1 _ _ eq_refl 2)
   |exact(physical 1 _ _ eq_refl 6)|exact(physical 2 _ _ eq_refl 2)
   |exact(natural 0 _ _ eq_refl(stored 0 ltac:(cbn;lia)))
   |exact(natural 1 _ _ eq_refl(stored 1 ltac:(cbn;lia)))
   |exact(natural 3 _ _ eq_refl(sort_field _ _ _ (fields 5)))].
Qed.
Theorem write G X L U P k a B (kind:In k types)(raw:derives G(model U P(Succ U)))
 (six:derives G(TypingProgram.model X P(Succ U)L))(room:derives G(Le(Workspace.price B)X))
 (head:Install.fit G B(WeakRows.head k a))(kids:premises G L(Succ X)(recursive_rows k a))
 (orig:premises G P(Succ U)(original k a)):derives G(fact L(Succ X)ArithmeticCheckerProgram.Rule(WeakRows.head k a)).
Proof.
 pose(inc:=transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 256 G B)room).
 assert(wide:Install.fit G X(WeakRows.head k a))by(intros t h;exact(transitive _ _ _ _(head t h)inc)).
 pose(out:=TypingRows.install G X P(Succ U)L k a six(registers _ _ _ _ _ _ _ kind raw wide kids orig)
  (joined _ _ _ _ kids)(joined _ _ _ _ orig)).
 destruct k;cbn in kind;try solve[exfalso;clear -kind;intuition discriminate].
 all: apply out;[apply eq_reflexivity|eapply transitive;[apply Install.typing_address;exact head|exact room]].
Qed.
Print Assumptions write.
