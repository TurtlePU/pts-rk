(** Read the dependent lookup into the precise raw table used by the new
    CVar. The scratch model for transport is allocated here. Recovery uses
    the receiving context and the actual transported row to bound the index. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticContextLookupRecovery ArithmeticContextLookupModelSyntax
 ArithmeticOriginalModelExistence ArithmeticIndexBump ArithmeticFusedLookupIndex ArithmeticSourceModelWitnesses
 ArithmeticContextInsertionSyntax ArithmeticCallSyntax ArithmeticTermTowerBounds.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptErasureShift Require Import Resources Clause.
From ManuscriptOperandInsertion Require TypeLookup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Lemma pay G b:derives G(Le(ArithmeticContextLookupModelSyntax.completion_limit b)(Workspace.price b)).
Proof. pose proof(Workspace.pay G(ArithmeticContextLookupModelSyntax.completion_limit(Var 0))(fun _=>b)b
 ltac:(vm_compute;lia)(fun _=>reflexive _ _))as p;rewrite ArithmeticContextLookupModelSyntax.completion_limit_subst in p;exact p. Qed.
Theorem lookup G a V I z B n D D' k i j t t'
 (F:derives G(funded a))(room:derives G(Le(Workspace.price(a 6))(a 8)))
 (bank:derives G(ArithmeticContextInsertionSyntax.model V(a 9)(Succ(a 8))B(Succ z)I(Succ V)))
 (path:derives G(ArithmeticContextInsertionSyntax.insertion I(Succ V)n D k D'))
 (oldctx:derives G(raw(a 4)(a 5)Context[n;D]))(newctx:derives G(raw(a 6)(a 7)Context[Succ n;D']))
 (old:derives G(raw(a 2)(a 3)Lookup[D;i;t]))(shift:derives G(graph(a 6)(a 7)k t t'))
 (index:derives G(ArithmeticIndexBump.bump k i j)):derives G(raw(a 8)(a 9)Lookup[D';j;t']).
Proof.
 pose(Y:=Workspace.price(a 8));eapply ex_elim;[exact(ArithmeticOriginalModelExistence.exists_model G Y(Succ Y))|].
 match goal with |-derives (?P::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G P);
 pose(out:=and_right _ _ _(here J P));pose(w:=mapped(rn S)a)end.
 pose proof(m _ F)as fr;rewrite funded_ren in fr;pose(M:=base _ w fr).
 pose proof(m _ room)as rm;cbn[rename_formula]in rm;unfold Workspace.price in rm;rewrite ArithmeticTermTowerBounds.iterate_rename in rm.
 pose proof(m _ bank)as bank1;rewrite ArithmeticContextInsertionSyntax.model_rename in bank1.
 pose proof(m _ path)as path1;rewrite ArithmeticContextInsertionSyntax.insertion_rename in path1.
 pose proof(m _ oldctx)as ctx;pose proof(m _ newctx)as fresh;pose proof(m _ old)as row;unfold raw in ctx,fresh,row;rewrite fact_rename in ctx,fresh,row.
 pose proof(m _ shift)as edge;rewrite graph_ren in edge.
 pose proof(m _ index)as bump;rewrite ArithmeticIndexBump.bump_rename in bump.
 pose(W:=Workspace.price(w 8)).
 match goal with |-derives ?J _=>assert(om:derives J (model W(Var 0)(Succ W)))end.
 { unfold Y,Workspace.price,shift_term in out;rewrite !ArithmeticTermTowerBounds.iterate_rename in out;exact out. }
 pose(ctx1:=to_end _ w _ _ fr fresh).
 pose(found:=TypeLookup.read _ w W(Var 0)(rn S V)(rn S I)(rn S z)(rn S B)(rn S n)(rn S D)(rn S D')
 (rn S k)(rn S i)(rn S j)(rn S t)(rn S t')fr om(reflexive _ _)bank1 path1 ctx ctx1 row edge bump).
 match type of om with derives ?J _=>pose(inc:=ArithmeticTermTowerBounds.increasing 256 J (w 8)) end.
 pose(ctx2:=copy _ _ _ _ _ _ _ inc(target_raw _ _ M)om ctx1).
 unfold shift_formula,raw;rewrite fact_rename.
 exact(ArithmeticContextLookupRecovery.recover _ _ _ _ _ _ _ _ _ _ _ (shift_raw _ _ M)(target_raw _ _ M)om
 (transitive _ _ _ _ (pay _ (w 6))rm)inc fresh(ArithmeticFusedLookupIndex.bound _ _ _ _ _ _ _ om ctx2 found)found).
Qed.
Print Assumptions lookup.
