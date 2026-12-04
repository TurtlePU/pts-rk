(** Bounded induction on the original six proof with a counter for the
    paid growth of hidden classifier and telescope fields. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerProgram ArithmeticFusedSymbolicVectorClock ArithmeticLeastModelSubstitution ArithmeticFormulaActions ArithmeticTermTowerBounds
 ArithmeticHornModelSubstitution ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticArgumentPruning.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows TypingViews GradeInduction.
From ManuscriptArithmeticTyping Require ErasureFunctionViews.
From ManuscriptProbeTelescope Require ClockEquality WeakRows WeakState TypingInduction.
From ManuscriptCompactPrice Require Budget Children.
From ManuscriptOperandWeakening Require Install.
From ManuscriptCompactTyping Require Goal Guards InstallRows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation rn:=rename_term.
Local Abbreviation act:=WeakState.act. Local Abbreviation value:=ArithmeticFusedSymbolicVectorClock.value.
Local Abbreviation op:=ArithmeticCheckerProgram.Rule. Local Abbreviation regs:=TypingInduction.regs.
Local Abbreviation fields:=TypingInduction.fields_of. Local Abbreviation hdrow:=WeakRows.head.
Definition room z:=it 400(Budget.ceiling z).
Definition fund(p:env):=And(model(p 3)(p 2)(Succ(p 3)))(And(model(p 5)(p 6)(Succ(p 5)))
 (And(TypingProgram.model(p 7)(p 6)(Succ(p 5))(p 8))(And(Le(room(p 4))(p 5))(Le(room(p 4))(p 7))))).
Lemma fund_sub p:subst_formula p(fund Var)=fund p.
Proof. unfold fund,room,TypingProgram.model;cbn [subst_formula];
 rewrite !ArithmeticHornModelSubstitution.original_model_subst,ArithmeticLeastModelSubstitution.least_subst,
 ArithmeticHornModelSubstitution.relative_operator_subst,!ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma at_visit G p j (F:derives G(fund p))(old:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))(depth:derives G(Le j(p 4))):
 Guards.models G p(Budget.price(p 4)j).
Proof.
 pose(env:=and_right _ _ _ F);pose(s:=and_right _ _ _ env);pose(R:=and_right _ _ _ s).
 pose(b:=ArithmeticTermTowerBounds.monotone 400 _ _ _(Budget.limit G(p 4)j depth)).
 exact(Guards.Models _ _ _(and_left _ _ _ F) old(and_left _ _ _ env)(and_left _ _ _ s)
  (transitive _ _ _ _ b(and_left _ _ _ R))(transitive _ _ _ _ b(and_right _ _ _ R))).
Qed.
Definition originals:=forall G p B k a,Guards.models G p B->In k types->Install.fit G B(hdrow k a)->
 derives G(fact(p 1)(Succ(p 0))op(hdrow k a))->premises G(p 1)(Succ(p 0))(recursive_rows k a)->
 premises G(p 2)(Succ(p 3))(original k a)->premises G(p 6)(Succ(p 5))(original k a).
Definition recursive G p k a:=forall i ys,nth_error(recursive_rows k a)i=Some(op,ys)->derives G(value 7 Goal.schema p(regs ys)).
Lemma rec_move G J p a k f (m:moves G J f)(member:In k types)(I:recursive G p k a):recursive J(act f p)k(act f a).
Proof. intros i ys h;rewrite <-(WeakRows.child_ren _ _ _ member),nth_error_map in h.
 destruct(nth_error(recursive_rows k a)i)as [[o ts]|]eqn:eq;inversion h;subst.
 pose proof(m _ (I i _ eq))as d;rewrite ArithmeticFusedSymbolicVectorClock.value_ren in d.
 eapply(eq_rect _ (derives J)d _);apply ArithmeticFusedSymbolicVectorClock.value_ext;[reflexivity|intros;apply WeakRows.reg_ren].
Qed.
Definition op_dec(o:opcode):{o=op}+{o<>op}. Proof. decide equality. Defined.
Lemma visit (outer:originals) G p k a j (member:In k types)(ctx:Guards.models G p (Budget.price(p 4)j))
 (head:derives G(fact(p 1)(Succ(p 0))op(hdrow k a)))(kids:premises G(p 1)(Succ(p 0))(recursive_rows k a))
 (raw:premises G(p 2)(Succ(p 3))(original k a))(I:recursive G p k a)
 (count:derives G(Le(Add j(nth 3(hdrow k a)Zero))(p 4)))(fit:Install.fit G(Budget.price(p 4)j)(hdrow k a)):
 derives G(fact(p 8)(Succ(p 7))op(hdrow k a)).
Proof.
 pose(R:=Guards.oldraw _ _ _ ctx);pose(B:=Budget.price(p 4)j).
 eapply(InstallRows.write G(p 7)(p 8)(p 5)(p 6)k a B member(Guards.raw _ _ _ ctx)(Guards.six _ _ _ ctx)).
 - eapply transitive;[|exact(Guards.rx _ _ _ ctx)];apply ArithmeticTermTowerBounds.height_monotone;lia.
 - exact fit.
 - intros i o ys h;destruct(op_dec o)as [->|other];[|exact(Guards.non_typing _ _ _ _ _ ctx member fit kids raw _ _ _ h other)].
   destruct(Children.at_child G(p 3)(p 2)(p 4)j k a i ys R raw h fit count)as [next fields_fit].
   pose proof(I i ys h)as ih;rewrite Goal.at_fields in ih.
   pose(depth:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G(Succ j)(nth 3 ys Zero)) next).
   rewrite <-(TypingInduction.child_shape _ _ _ _ h).
   apply(Goal.use G p(regs ys)(Succ j)ih depth next);rewrite (TypingInduction.child_shape _ _ _ _ h);exact fields_fit.
 - exact(outer G p B k a ctx member fit head kids raw).
Qed.
Lemma seven k a f (member:In k types):fields(act f(regs(hdrow k a)))=hdrow k(act f a).
Proof. rewrite <-WeakRows.head_ren by exact member.
 destruct k;cbn in member;try solve[exfalso;intuition discriminate];reflexivity. Qed.
Theorem cases (outer:originals):TypingInduction.handles Goal.schema(fund Var).
Proof.
 intros G p a x k member M F old bounds shape kids native I.
 eapply(ClockEquality.transfer _ 7 _ p(regs(hdrow k a))x).
 { intros [|[|[|[|[|[|[|i]]]]]]] hi;try lia;first[exact(shape 3)|exact(shape 0)|exact(shape 1)|exact(shape 2)|
  exact(shape 4)|exact(shape 5)|exact(shape 6)]. }
 rewrite Goal.at_fields;apply Goal.introduce;intros J f m j jb count fit.
 rewrite seven in fit|-* by exact member.
 pose proof(m _ F)as env;rewrite ArithmeticFormulaActions.rename_subst_formula,fund_sub in env.
 pose proof(m _ M)as src;rewrite model_ren in src.
 pose proof(m _ (WeakRows.exact_input _ _ _ _ _ member old shape))as row;rewrite fact_rename,WeakRows.head_ren in row by exact member.
 pose proof(ErasureFunctionViews.move_premises _ _ _ _ _ _ m kids)as sub;rewrite WeakRows.child_ren in sub by exact member.
 pose proof(ErasureFunctionViews.move_premises _ _ _ _ _ _ m native)as raws;rewrite WeakRows.raw_ren in raws by exact member.
 apply(visit outer J(act f p)k(act f a)j member(at_visit _ _ _ env src jb)row sub raws(rec_move _ _ _ _ _ _ m member I));[|exact fit].
 rewrite <-(WeakRows.head_ren _ _ _ member),ArithmeticArgumentPruning.nth_rename;exact count.
Qed.
Theorem recover (outer:originals) G p x (M:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))
 (F:derives G(fund p))(T:derives G(TypingInduction.judgment p x))(fit:Install.fit G(p 4)(fields x)):
 derives G(fact(p 8)(Succ(p 7))op(fields x)).
Proof.
 pose proof(TypingInduction.over_typing Goal.schema(fund Var)Goal.bounded_schema(cases outer)G p x M
  ltac:(rewrite fund_sub;exact F)T)as I;rewrite Goal.at_fields in I.
 apply(Goal.use G p x Zero I (zero _ _)).
 - apply left_equality with (s:=x 0);[apply symmetry,ArithmeticAdditionOrder.left_zero|apply fit;cbn;auto].
 - intros t h;exact(transitive _ _ _ _ (fit t h)(Budget.seed G(p 4))).
Qed.
Print Assumptions recover.
