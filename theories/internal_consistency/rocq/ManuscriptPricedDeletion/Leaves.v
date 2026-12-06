(** Run the formation and index clauses against a chosen payload. A product
    also needs the actual active operand erasure and room for its two cuts. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFusedSymbolicVectorClock ArithmeticTreeDeductions
 ArithmeticTypedVariable ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptDeletionWalk Require Import Invariant Services Rules.
From ManuscriptDeletionWalk Require Sort VariableRule Product ProductRule.
From ManuscriptDeletionReach Require Driver Leaf Request.
From AgreementIntegration Require AgreementRebase.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Inductive kind:=sort_leaf|variable_leaf|product_leaf.
Definition tag k:=match k with sort_leaf=>CSort|variable_leaf=>CVar|product_leaf=>CProduct end.
Definition shape k (p x:env):=Eq(x 0)(unary(tag k)(p 33)).
Definition funding (p w:env):=And(erases(p 14)(p 15)(w 1)(w 5)(p 35))
 (And(Le(w 1)(p 34))(And(Le(w 11)(p 34))(Le(it 512(p 34))(p 12)))).
Definition guard k p x w:=match k with
 |product_leaf=>And(shape k p x)(funding p w)|_=>shape k p x end.
Definition formula k:=guard k(fun i=>Var(23+i))(fun i=>Var(16+i))Var.
Lemma small k:bounded(formula k).
Proof. destruct k;try solve[apply bounded_eq];apply bounded_and;[apply bounded_eq|].
 apply bounded_and;[apply fact_bounded|apply bounded_and;[apply bounded_le|apply bounded_and;apply bounded_le]]. Qed.
Lemma literal k p x w:Request.test(formula k)p x w=guard k p x w.
Proof.
 destruct k;unfold Request.test,ArithmeticFusedSymbolicVectorClock.value,formula,guard,shape,funding,erases;
 cbn [subst_formula];rewrite ArithmeticTypedVariable.unary_subst;
 try rewrite fact_subst,ArithmeticTermTowerBounds.iterate_subst;reflexivity.
Qed.
Lemma shaped k G p x w (s:derives G(Request.test(formula k)p x w)):derives G(shape k p x).
Proof. rewrite literal in s;destruct k;first[exact s|exact(and_left _ _ _ s)]. Qed.
Lemma product:Driver.branch (formula product_leaf)(fixed Var)ax_pi.
Proof.
 intros G p a w env old head registers children original IH fit g req;rewrite fixed_sub in env.
 rewrite literal in g;pose(grant:=and_right _ _ _ g).
 pose(b:=raw_banks _ p env);pose(inc:=transitive _ _ _ _(sz _ _ b)(zw _ _ b)).
 pose(cp:=LookupBanks.copy _ _ b 0 10 ltac:(cbn;auto)ltac:(cbn;tauto)inc).
 pose(gr:=and_intro _ _ _ (cp _ _(original 0 _ _ eq_refl))(and_intro _ _ _ (cp _ _(original 1 _ _ eq_refl))
  (and_intro _ _ _ (cp _ _(original 2 _ _ eq_refl))(cp _ _(original 3 _ _ eq_refl))))).
 pose(D:=ProductRule.Site G p a w env req gr fit).
 pose(raw:=model_at b 10 ltac:(cbn;tauto));pose(M:=receiver _ p 0 _ eq_refl env).
 pose(copy:=fun xs(d:derives G(fact(p 1)(Succ(p 0))Code xs))=>
 AgreementRebase.store G(p 3)(p 2)(p 0)(p 1)(p 12)(p 13)(p 14)(p 15)Code xs
 (model_at b 0 ltac:(cbn;auto))raw inc old M(receiver _ p 10 _ eq_refl env)d).
 pose(depth:=and_left _ _ _(and_right _ _ _(and_left _ _ _ req))).
 pose(dom:=transport_input _ _ _ _ _ _ _ _ depth(eq_reflexivity _ _)(copy _ (children 1 _ _ eq_refl))).
 pose(cod:=transport_input _ _ _ _ _ _ _ _ (successor _ _ _ depth)(eq_reflexivity _ _)(copy _ (children 2 _ _ eq_refl))).
 pose(amount:=and_right _ _ _ grant);pose(rest:=and_right _ _ _ amount).
 exact(ProductRule.at_cut G p a w(p 35)(p 34)D(and_intro _ _ _ dom cod)
 (and_left _ _ _ grant)(and_left _ _ _ amount)(and_left _ _ _ rest)(and_right _ _ _ rest)).
Qed.
Theorem run k G p x w (E:derives G(fixed p))(M:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))
 (old:derives G(TypingInduction.judgment p x))(zero:derives G(Eq(w 0)Zero))
 (fit:forall i,i<16->derives G(Le(w i)(p 25)))(guarded:derives G(guard k p x w))
 (req:derives G(inputs p x w)):derives G(answer p x w).
Proof.
 apply(Request.invoke G(formula k)p x w);[|exact zero|exact fit|rewrite literal;exact guarded|exact req].
 eapply(Driver.run (formula k)(fixed Var)(small k));[|exact M|rewrite fixed_sub;exact E|exact old].
 intros rule member. destruct rule;cbn in member;try solve[exfalso;intuition discriminate].
 all:destruct k;try solve[apply Leaf.adapt;[intros a [|[|i]] ys;try destruct i;discriminate|exact Sort.deduct]]
  ;try solve[apply Leaf.adapt;[intros a [|[|i]] ys;try destruct i;discriminate|exact VariableRule.deduct]]
  ;try solve[exact product].
 all:intros I u a v env model head regs recs originals IH bounds test request;apply false_elim;
   pose proof(shaped _ _ _ _ _ test)as bad;unfold shape in bad;
   eapply ArithmeticTreeDeductions.unary_distinct;[|exact bad];discriminate.
Qed.
Print Assumptions run.
