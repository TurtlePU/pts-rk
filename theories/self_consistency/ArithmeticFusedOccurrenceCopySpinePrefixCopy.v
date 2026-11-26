(** Follow the left prefix through the original substitution relation.
    The operator prefix can be priced or described independently of any
    of the transformed application arguments. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticClauseRenaming ArithmeticLocalAssignments ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticBinaryConstructors ArithmeticRankedOccurrenceInduction ArithmeticUniformSweepInduction ArithmeticSubstitutionNodeView
 ArithmeticFusedOccurrenceCopySpinePrefix ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopySpinePrefixCopy.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp). Local Abbreviation rm:=ArithmeticCheckerFacts.model. Local Abbreviation raw:=ArithmeticCheckerFacts.fact. Local Abbreviation holds:=ArithmeticFusedOccurrenceCopySpinePrefix.holds.
Local Abbreviation prefix:=ArithmeticFusedOccurrenceCopySpinePrefix.prefix. Local Abbreviation step:=ArithmeticFusedOccurrenceCopySpinePrefix.segment. Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test.
Definition point A(p:fs)t u:=Imp(raw(p 2)(Succ(p 1))Substitute[p 3;p 4;t;u])(holds A p u).
Definition all A (p:fs)t:=alls 1(p 0)(point A(ren(fun k=>1+k)p)(up 1 t)(Var 0)).
Lemma point_ext A p q t u(E:forall i,p i=q i):point A p t u=point A q t u.
Proof. unfold point,holds;repeat rewrite E;rewrite(ArithmeticRankedOccurrenceInduction.test_ext A p q _ _ _ _ _ _ E);reflexivity. Qed.
Lemma point_ren A p t u g:rename_formula g(point A p t u)=point A(ren g p)(rn g t)(rn g u).
Proof. unfold point,holds;cbn [rename_formula];rewrite ArithmeticCheckerFacts.fact_rename,ArithmeticRankedOccurrenceInduction.test_rename;reflexivity. Qed.
Lemma point_sub A p t u g:subst_formula g(point A p t u)=point A(sub g p)(st g t)(st g u).
Proof. unfold point,holds;cbn [subst_formula];rewrite ArithmeticCheckerFacts.fact_subst,ArithmeticRankedOccurrenceInduction.test_subst;reflexivity. Qed.
Lemma all_ext A p q t(E:forall i,p i=q i):all A p t=all A q t.
Proof. unfold all;rewrite(E 0);f_equal;apply point_ext;intro i;unfold ren;rewrite E;reflexivity. Qed.
Lemma all_ren A p t g:rename_formula g(all A p t)=all A(ren g p)(rn g t).
Proof. unfold all;rewrite all_block_rename,point_ren,up_rename;f_equal;apply point_ext;intro i;apply up_rename. Qed.
Lemma all_sub A p t g:subst_formula g(all A p t)=all A(sub g p)(st g t).
Proof. unfold all;rewrite block_subst,point_sub,lifted_up;f_equal;apply point_ext;intro i;apply lifted_up. Qed.
Definition action A(p:fs)(_ _:term)t(_ _ _:term):=all A p t.
Definition motive A:=ArithmeticRankedOccurrenceInduction.Motive(action A)
 (fun p c n t l i j=>ltac:(apply alls_bounded,bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticRankedOccurrenceInduction.test_bounded]))
 (fun p q c n t l i j e=>all_ext A p q t e)(fun p c n t l i j g=>all_ren A p t g)(fun p c n t l i j g=>all_sub A p t g).
Definition apply_at G A p t u(H:derives G(all A p t))(B:derives G(Le u(p 0)))(R:derives G(raw(p 2)(Succ(p 1))Substitute[p 3;p 4;t;u])):derives G(holds A p u).
Proof. pose(s:=fun _:nat=>u);pose proof(assigned 1 G(p 0)_ s ltac:(intros;exact B) H)as rule;rewrite point_sub,assign_up,(point_ext A _ p _ _ (fun i=>assign_up 1 s(p i)))in rule;exact(imp_elim _ _ _ rule R). Defined.
Definition intro G A p t(go:forall J g u,ext G J g->derives J(Le u(rn g(p 0)))->derives J(raw(rn g(p 2))(Succ(rn g(p 1)))Substitute[rn g(p 3);rn g(p 4);rn g t;u])->derives J(holds A(ren g p)u)):derives G(all A p t).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;set(g:=fun i=>1+i);eapply(go _ g(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply under;apply ArithmeticClauseAssignments.variable_bound;cbn;lia|apply here]. Defined.
Definition change G A p t u(E:derives G(Eq t u))(H:derives G(holds A p t)):derives G(holds A p u).
Proof. eapply(ArithmeticUniformSweepInduction.move G A p Zero Zero t Zero Zero Zero Zero Zero u Zero Zero Zero);first[apply eq_reflexivity|exact E|exact H]. Defined.
Definition extend G A p f x u(M:derives G(rm(p 1)(p 2)(Succ(p 1))))(S:step G A p(p 0))(R:derives G(raw(p 2)(Succ(p 1))Substitute[p 3;p 4;app f x;u]))(B:derives G(Le u(p 0)))(H:derives G(all A p f)):derives G(holds A p u).
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 3(p 1));[|exact(ArithmeticSubstitutionNodeView.node_view G ArithmeticBinaryConstructors.AppNode(p 1)(p 2)(p 3)(p 4)f x u M R)].
 unfold raise,holds;rewrite ArithmeticRankedOccurrenceInduction.test_rename;set(g:=fun i=>3+i);match goal with |-derives (?V::?J) _=>set(K:=V::J);pose(m:=ArithmeticSourceModelWitnesses.under_block 3 G(p 1)V);pose(v:=here J V)end.
 pose(eq:=and_left _ _ _ v);pose(left:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ v)));pose proof(m _ H)as ih;rewrite all_ren in ih.
 assert(b:derives K(Le(app(Var 2)(Var 1))(rn g(p 0))))by(eapply left_equality;[exact eq|exact(m _ B)]).
 eapply change;[apply symmetry;exact eq|eapply(S K g(Var 2)(Var 1)m b)].
 eapply apply_at;[exact ih|eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact b]|exact left].
Defined.
Definition step_ren G A p S0 J g(m:ext G J g)(S:step G A p S0):step J A(ren g p)(rn g S0).
Proof. intros K h f x next b prev;pose(z:=fun i=>h(g i));pose(both:=ArithmeticRankedOccurrenceInduction.compose _ _ _ _ _ m next).
 assert(eq:forall i,ren h(ren g p)i=ren z p i)by(intro i;exact(rename_term_comp (p i) h g)).
 unfold holds in prev|-*;rewrite(ArithmeticRankedOccurrenceInduction.test_ext A _ _ _ _ _ _ _ _ eq)in prev;rewrite(ArithmeticRankedOccurrenceInduction.test_ext A _ _ _ _ _ _ _ _ eq);eapply(S K z f x both);[unfold z;rewrite <-(rename_term_comp S0 h g);exact b|exact prev].
Defined.
Theorem through G A p h t u(M:derives G(rm(p 1)(p 2)(Succ(p 1))))(S:step G A p(p 0))
 (F:derives G(prefix(p 0)h t))(H:derives G(Le h(p 0)))(T:derives G(Le t(p 0)))(B:derives G(Le u(p 0)))
 (initial:derives G(all A p h))(R:derives G(raw(p 2)(Succ(p 1))Substitute[p 3;p 4;t;u])):derives G(holds A p u).
Proof.
 eapply apply_at;[|exact B|exact R];eapply(ArithmeticFusedOccurrenceCopySpinePrefix.induction G(motive A)p(p 0)h t H T F initial).
 intros J g f x mv bound ih;apply intro;intros K z out next ob red;pose(more:=ArithmeticRankedOccurrenceInduction.compose _ _ _ _ _ mv next).
 pose proof(more _ M)as m;rewrite ArithmeticCheckerFacts.model_rename in m;pose proof(next _ ih)as child;change(derives K (rename_formula z(all A(ren g p)f)))in child;rewrite all_ren in child.
 eapply(extend K A(ren z(ren g p))(rn z f)(rn z x)out);[unfold ren;rewrite !rename_term_comp;exact m|exact(step_ren _ _ _ _ _ _ next(step_ren _ _ _ _ _ _ mv S))|rewrite <-ArithmeticBinaryConstructors.binary_rename;exact red|exact ob|exact child].
Qed.
End ArithmeticFusedOccurrenceCopySpinePrefixCopy.
Print Assumptions ArithmeticFusedOccurrenceCopySpinePrefixCopy.through.
