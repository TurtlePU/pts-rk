From ManuscriptLookupInduction Require Query Funding Child.
From ManuscriptLookupExtension Require Extension Step.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptLookupPrice Require Schedule.
From ManuscriptFormationOperator Require Reserve Packet Side.
From ManuscriptWeakPrice Require Price.
From ManuscriptFormationGraph Require RuleGraph CutWalk CutClause.
From ManuscriptArithmeticDecoration Require TagInductionChildren.
From SourceInduction Require Import Assembler.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceContextOrigin ArithmeticNormalLookupValues ArithmeticCallArguments ArithmeticCallCongruence ArithmeticBinaryConstructors ArithmeticTreeDeductions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw e:=(derives _ (model(e 0)(e 1)(Succ(e 0)))).
Local Abbreviation form:=Query.Origin.form.

Import ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction.
Local Abbreviation hist e c:= (ArithmeticInductionSyntax.before(property Query.schema e)c).
Lemma moved_history G J f e c (m:extends G J f)(history:derives G(hist e c)):
 derives J(hist(acted f e)(rn f c)).
Proof. pose proof(m _ history)as h;rewrite ArithmeticInductionSyntax.before_rename,property_rename in h;exact h. Qed.

Lemma join G j key cs c child tail (whole:derives G(Eq(pair_term j(pair_term key cs))c))
 (cell:derives G(Eq(pair_term child tail)cs)):
 derives G(Eq(pair_term j(pair_term key(pair_term child tail)))c).
Proof. eapply ArithmeticEquality.transitivity;[|exact whole].
 apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact cell]]. Qed.

Lemma forward cl (sh:layout cl) kp kc d D v u js tag reg
 (label:judgment sh=form kp d D v)(kids:subgoals sh=form kc d D u::js)(key:rule_code sh=pair_term tag reg):
 local_with_prior Query.schema ambient cl sh.
Proof.
 intros G e c cs H M E _ C _ _ past _. unfold assumptions,ambient in H;rewrite frame_sub in H.
 rewrite kids in C;rewrite key in E.
 apply(with_head _ _ _ _ _ _ _ M C);intros J f mf child tl cell tr _.
 pose proof(mf _ E)as whole;cbn [rename_formula]in whole;rewrite !ArithmeticCallSyntax.pair_rename in whole.
 pose(eq:=join _ _ _ _ _ _ _ whole cell).
 pose(below:=Child.below _ _ _ _ _ _ eq).
 change(derives J(source(acted f e)child(rn f(form kc d D u))))in tr.
 pose proof(prior _ _ _ _ _ _ (moved_history _ _ _ _ _ mf past)below tr)as sv.
 rewrite Query.at_env in sv;rewrite Query.Origin.form_rename in tr,sv.
 rewrite result_rename,label,Query.Origin.form_rename,Query.at_env;apply Query.install.
 intros K g more p l idx z ix X req lk.
 pose proof(more _ tr)as tr2;rewrite source_rename,Query.Origin.form_rename in tr2.
 pose proof(Child.service_move _ _ _ _ _ _ more sv)as s2;rewrite Query.Origin.form_rename in s2.
 pose proof(more _ eq)as eq2;cbn[rename_formula]in eq2;rewrite !ArithmeticCallSyntax.pair_rename in eq2.
 change(derives G(frame e))in H;change(derives G(model(e 0)(e 1)(Succ(e 0))))in M.
 moved mf H f1. moved more f1 f2. moved mf M m1. moved more m1 m2.
 exact(Child.forward _ _ _ _ _ _ _ _ kc _ _ _ _ _ _ _ _ _ m2 f2 eq2 tr2 s2 req lk).
Qed.

Lemma code_inst I e t j:inst t(result I(acted S e)(Var 0)(shift_term j))=result I e t j.
Proof. unfold inst;rewrite result_subst,instantiate_shift_term;apply result_ext;intro i;apply instantiate_shift_term. Qed.
Lemma code_eq G I e b c j (eq:derives G(Eq b c))(h:derives G(result I e b j)):derives G(result I e c j).
Proof. pose proof(eq_subst G b c(result I(acted S e)(Var 0)(shift_term j)))as move;rewrite !code_inst in move;exact(move eq h). Qed.

Lemma declaration G e (a:nat->term) child
 (M:derives G(model(e 0)(e 1)(Succ(e 0))))(F:derives G(frame e))
 (guards:derives G(RuleGraph.guard(e 0)(e 1)RuleGraph.extend a))
 (tr:derives G(source e child(Physical.declaration a)))(sv:Query.service G e child(Physical.declaration a)):
 derives G(result Query.schema e(Step.parent a child)(cj(a 3)(binary GExtend(a 1)(a 4)))).
Proof.
 rewrite Query.at_env;apply(Query.install _ _ _ Query.Origin.wf_case _ _ Zero).
 intros J f m p l i z ix X req lk.
 rewrite Step.parent_ren in req|-*;rewrite ArithmeticBinaryConstructors.binary_rename in lk|-*.
 moved m M MM. moved m F FF.
 pose proof(m _ guards)as gd;unfold RuleGraph.guard in gd;rewrite CutWalk.values_ren in gd.
 pose proof(m _ tr)as tr1;rewrite source_rename,Extension.decl_ren in tr1.
 pose proof(Child.service_move _ _ _ _ _ _ m sv)as sv1;rewrite Extension.decl_ren in sv1.
 exact(Child.extension J(acted f e)_ _ _ _ _ _ _ _ MM FF gd tr1 sv1 req lk).
Qed.

Lemma extend:local_with_prior Query.schema ambient _ (RuleGraph.shape RuleGraph.extend).
Proof.
 intros G e c cs F M E _ C _ gd past _.
 unfold assumptions,ambient in F;rewrite frame_sub in F;change(derives G(frame e))in F.
 change(derives G(model(e 0)(e 1)(Succ(e 0))))in M.
 change(derives G(RuleGraph.guard(e 0)(e 1)RuleGraph.extend Var))in gd.
 change(derives G(children(e 0)(e 1)cs[Physical.declaration Var]))in C.
 apply(with_head _ _ _ _ _ _ _ M C);intros J f m child tl cell tr tail.
 moved m M MM. moved m F FF.
 pose(ending:=TagInductionChildren.empty _ _ _ _ MM tail).
 assert(cell0:derives J(Eq(pair_term child(codes []))(rn f cs))).
 { eapply ArithmeticEquality.transitivity;[|exact cell];apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact ending]. }
 change(derives G(Eq(pair_term(RuleGraph.label RuleGraph.extend Var)(pair_term(RuleGraph.key RuleGraph.extend Var)cs))c))in E.
 pose proof(m _ E)as whole;cbn [rename_formula]in whole;rewrite !ArithmeticCallSyntax.pair_rename,CutClause.key_ren,CutClause.label_ren in whole.
 pose(eq:=join _ _ _ _ _ _ _ whole cell0);pose(below:=Child.below _ _ _ _ _ _ eq).
 change(derives J(source(acted f e)child(rn f(Physical.declaration Var))))in tr;rewrite Extension.decl_ren in tr.
 pose proof(prior _ _ _ _ _ _ (moved_history _ _ _ _ _ m past)below tr)as sv;rewrite Query.at_env in sv.
 pose proof(m _ gd)as gd1;unfold RuleGraph.guard in gd1;rewrite CutWalk.values_ren in gd1.
 rewrite result_rename;eapply code_eq;[exact eq|].
 exact(declaration _ (acted f e)_ child MM FF gd1 tr sv).
Qed.

Lemma empty_case:local_with_prior Query.schema ambient _ (RuleGraph.shape RuleGraph.empty).
Proof.
 intros G e c cs _ M _ _ _ _ _ _ _;rewrite Query.at_env;apply(Query.install _ _ _ Query.Origin.wf_case _ _ Zero).
 intros J f m p l i z ix X req lk;apply false_elim.
 change(derives G(model(e 0)(e 1)(Succ(e 0))))in M;moved m M raw1.
 exact(ArithmeticNormalLookupValues.empty_lookup _ _ _ _ _ raw1 lk).
Qed.

Local Ltac first_child kp kc:=
 let payload:=lazymatch kc with Query.Origin.wf_case=>constr:(Zero)|_=>open_constr:(_) end in
 eapply(forward _ _ kp kc(Var 0)(Var 1)_ payload);reflexivity.

Definition all_rules:rule_cases_with_prior Query.schema ambient.
Proof.
 unfold rule_cases_with_prior;cbn [ArithmeticCheckerRules.rules cases_with_prior].
 split;[exact empty_case|]. split;[exact extend|].
 do 2(split;[first_child Query.Origin.type_case Query.Origin.wf_case|]).
 do 4(split;[first_child Query.Origin.type_case Query.Origin.type_case|]).
 split;[first_child Query.Origin.equal_case Query.Origin.type_case|].
 do 2(split;[first_child Query.Origin.equal_case Query.Origin.equal_case|]).
 split;[first_child Query.Origin.equal_case Query.Origin.type_case|].
 do 4(split;[first_child Query.Origin.equal_case Query.Origin.equal_case|]);exact tt.
Qed.
Print Assumptions all_rules.
