(** Both tagger outputs on an original variable equal its written variable.
    Strip conversion only at the literal, strictly smaller first child. *)
From ManuscriptSourceSix Require Export SelectedTags.
From ManuscriptArithmeticElaboration Require Export LeafOccurrence SourceGrade.
From PTSrk.SelfConsistency Require Import ArithmeticHornProofs ArithmeticClauseInvariant ArithmeticHornInstanceSyntax.
From ManuscriptArithmeticDecoration Require Import SubjectTags Storage RuleStorage TagPackets TagInductionChildren TagInductionRules TagInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Local Abbreviation rn:=rename_term.
Local Abbreviation U:=(unary TSort).
Local Abbreviation v:=(unary TVar).
Local Abbreviation tr W R c j:=(fact R(Succ W)Tree[c;j]).
Local Abbreviation children W R cs js:=(fact R(Succ W)Children[cs;codes js]).
Local Abbreviation key k xs:=(pair_term (nc (SubjectTags.number k))(codes xs)).
Definition output W H c i:=TagPackets.ready_formula W H c (v i)(v i).
Lemma output_sub W H c i s:subst_formula s(output W H c i)=output(subst_term s W)(subst_term s H)(subst_term s c)(subst_term s i).
Proof. unfold output;rewrite TagPackets.formula_sub,ArithmeticTypedVariable.unary_subst;reflexivity. Qed.
Lemma output_ren W H c i f:rename_formula f(output W H c i)=output(rn f W)(rn f H)(rn f c)(rn f i).
Proof. unfold output;rewrite TagPackets.formula_ren,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition goal (e:nat->term) c j:=Imp (observed(e 0)j(e 3)(e 4)(v(e 5))) (output(e 0)(e 2)c(e 5)).
Definition template:=goal (fun i=>Var(2+i))(Var 1)(Var 0).
Lemma value e c j:result template e c j=goal e c j.
Proof. unfold result,template,goal;cbn [subst_formula];rewrite observed_sub,output_sub;reflexivity. Qed.
Lemma small:bounded template.
Proof. unfold template,goal;apply bounded_imp;[apply bounded_ex;constructor|].
 unfold output.
 unfold TagPackets.ready_formula;apply bounded_and;[apply fact_bounded|apply bounded_and;constructor]. Qed.

Lemma leaf G W R H c cs d D i a A (m:derives G(model W R(Succ W)))(tags:derives G(SubjectTags.model(Storage.ceiling W)H))
 (eq:derives G(Eq(v i)(v a)))
 (root:derives G(Eq(pair_term(tj d D(v i)A)(pair_term(key variable_case[d;D;i])cs))c))
 (src:derives G(tr W R c(tj d D(v i)A)))(ls:derives G(children W R cs[cj d D])):
 derives G(output W H c a).
Proof.
 eapply(LeafOccurrence.open_node G W R c cs variable_case _ [d;D;i] [cj d D] _ eq_refl eq_refl m root src ls).
 intros J f mf ps regs same bound _ _;rewrite output_ren.
 pose proof(mf _ tags)as tg;rewrite TagInductionRules.model_ren in tg.
 pose proof(mf _ eq)as E;cbn[rename_formula]in E;rewrite !ArithmeticArgumentPruning.unary_rename in E.
 eapply LeafOccurrence.at_code;[exact same|].
 pose (P:=formula_of _ _ _ _ _ _ (RuleStorage.seal J (rn f W)(rn f H) variable_case regs tg bound tt)).
 pose proof(eq_subst J (v(rn f i))(v(rn f a))(TagPackets.ready_formula(shift_term(rn f W))(shift_term(rn f H))
 (shift_term(node variable_case regs))(Var 0)(Var 0)))as cast.
 unfold inst in cast;rewrite !TagPackets.formula_sub,!instantiate_shift_term in cast;exact(cast E P).
Qed.
Lemma converted G e c cs d D t A B level (m:certificate G e)(tags:derives G(SubjectTags.model(Storage.ceiling(e 0))(e 2)))
 (hd:derives G(Eq d(e 3)))(hD:derives G(Eq D(e 4)))(ht:derives G(Eq t(v(e 5))))
 (root:derives G(Eq(pair_term(tj d D t B)(pair_term(key conversion_case[d;D;t;A;B;level])cs))c))
 (src:derives G(tr(e 0)(e 1)c(tj d D t B)))
 (ls:derives G(children(e 0)(e 1)cs[tj d D t A;ej d D A B(U level)]))
 (past:derives G(ArithmeticInductionSyntax.before(property template e)c)):
 derives G(output(e 0)(e 2)c(e 5)).
Proof.
 eapply(LeafOccurrence.open_node G (e 0)(e 1)c cs conversion_case _ [d;D;t;A;B;level] [tj d D t A;ej d D A B(U level)] _ eq_refl eq_refl m root src ls).
 intros J f mf ps regs same bound strict got. rewrite output_ren.
 pose proof(mf _ tags)as tg;rewrite TagInductionRules.model_ren in tg.
 pose proof(mf _ past)as history;rewrite ArithmeticInductionSyntax.before_rename,property_rename in history.
 pose (child:=got 0 ltac:(cbn;lia)).
 pose proof(prior _ template (acted f e)(rn f c)(nth 0 ps Zero) _ history (strict 0 ltac:(cbn;lia)) child)as ih;rewrite value in ih.
 pose (parent:=LeafOccurrence.intro_obs _ _ _ _ (rn f d)(rn f D)(rn f t)(rn f A) _ _ _ child (mf _ hd)(mf _ hD)(mf _ ht)).
 pose(known0:=imp_elim _ _ _ ih parent).
 pose (a:=TagInductionRules.decorate conversion_case regs (v(rn f(e 5))) (v(rn f(e 5))) Zero Zero).
 assert (index:regs 7=nth 0 ps Zero) by (unfold regs,TagInduction.registers;reflexivity).
 assert (old:RuleStorage.previous J (rn f(e 0))(rn f(e 2)) conversion_case a).
 { change (RuleStorage.ready J (rn f(e 0))(rn f(e 2)) (regs 7) (v(rn f(e 5))) (v(rn f(e 5)))). rewrite index.
   exact(evidence_of _ _ _ _ _ _ known0). }
 eapply LeafOccurrence.at_code;[exact same|]. rewrite <-(TagInductionRules.same_node conversion_case regs (v(rn f(e 5))) (v(rn f(e 5))) Zero Zero).
 exact(formula_of _ _ _ _ _ _ (RuleStorage.seal _ _ _ conversion_case a tg bound old)).
Qed.

Local Ltac start h := intros G e c cs tables raw rt tree kids _ guards past _;
 rewrite value;unfold goal;eapply LeafOccurrence.opening;intros J f mf T h;rewrite output_ren.
Local Ltac reject_j := let h:=fresh "match0" in start h;apply false_elim;
 first[eapply(ArithmeticTreeDeductions.unary_distinct _ GEmpty CVar);[discriminate|exact h]|
 eapply(ArithmeticTreeDeductions.unary_distinct _ ERefl CVar);[discriminate|exact h]].
Local Ltac fields h := destruct (ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ h) as [hd [hD [ht _]]].
Local Ltac models_here tables raw mf kids tree := unfold assumptions in tables;rewrite TagPackets.ambient_exact in tables;
 pose proof(mf _ tables)as tg;rewrite TagInductionRules.model_ren in tg;
 unfold certificate in raw;pose proof(mf _ raw)as mm;rewrite model_rename in mm;
 pose proof(mf _ kids)as items;rewrite fact_rename in items;pose proof(mf _ tree)as src;
 unfold source in src;rewrite fact_rename in src.
Lemma cases:rule_cases_with_prior template TagPackets.ambient.
Proof.
 unfold rule_cases_with_prior;cbn[ArithmeticCheckerRules.rules cases_with_prior all_layouts fst snd].
 repeat split;try exact tt.
 1,2:reject_j.
 - start match0;fields match0. apply false_elim;eapply(ArithmeticTreeDeductions.unary_distinct _ TSort TVar);[discriminate|exact ht].
 - start match0;fields match0;models_here tables raw mf kids tree.
   eapply leaf;[exact mm|exact tg|exact ht|exact(mf _ rt)|exact src|exact items].
 - start match0;fields match0. apply false_elim;eapply(ArithmeticTreeDeductions.unary_distinct _ TPi TVar);[discriminate|exact ht].
 - start match0;fields match0. apply false_elim;eapply(ArithmeticTreeDeductions.unary_distinct _ TLam TVar);[discriminate|exact ht].
 - start match0;fields match0. apply false_elim;eapply(ArithmeticTreeDeductions.unary_distinct _ TApp TVar);[discriminate|exact ht].
 - start match0;fields match0;models_here tables raw mf kids tree.
   pose proof(mf _ past)as prior0;rewrite ArithmeticInductionSyntax.before_rename,property_rename in prior0.
   eapply(converted J(acted f e));[exact mm|exact tg|exact hd|exact hD|exact ht|exact(mf _ rt)|exact src|exact items|exact prior0].
 - reject_j.
 - reject_j.
 - reject_j.
 - reject_j.
 - reject_j.
 - reject_j.
 - reject_j.
 - reject_j.
Qed.
Theorem from_tree G W R H c d D g T (md:derives G(model W R(Succ W)))(tagger:derives G(SubjectTags.model(Storage.ceiling W)H))
 (src:derives G(tr W R c(tj d D (v g) T))):derives G(output W H c g).
Proof.
 pose(e:=fun i=>nth i[W;R;H;d;D;g]Zero).
 assert (a:assumptions G TagPackets.ambient e) by (unfold assumptions;rewrite TagPackets.ambient_exact;exact tagger).
 pose proof(tree_with_prior _ template _ e c _ small cases a md src)as out;rewrite value in out.
 eapply imp_elim;[exact out|eapply LeafOccurrence.intro_obs;[exact src|apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity]].
Qed.
Print Assumptions converted.
Print Assumptions from_tree.
Lemma selected_variable G e i a (raw:derives G(SignedOriginal.original e))(tags:derives G(SubjectTags.model(Storage.ceiling(e 0))(e 2)))
 (P:derives G(SignedFamily.selected e(v i)a)):
 derives G(TaggerFunction.same(SignedFamily.full a)(SignedFamily.marks a)(v i)(v i)).
Proof. eapply TaggerFunction.unique;[exact tags|exact(and_left _ _ _ (and_left _ _ _ (and_right _ _ _ P)))|].
 exact(and_left _ _ _(from_tree _ _ _ _ _ _ _ _ _ raw tags(and_left _ _ _ P))). Qed.
Theorem independent G e e' i a b (raw:derives G(SignedOriginal.original e))(tags:derives G(SubjectTags.model(Storage.ceiling(e 0))(e 2)))
 (raw':derives G(SignedOriginal.original e'))(tags':derives G(SubjectTags.model(Storage.ceiling(e' 0))(e' 2)))
 (L:derives G(SignedFamily.selected e(v i)a))(R:derives G(SignedFamily.selected e'(v i)b)):
 derives G(TaggerFunction.same(SignedFamily.full a)(SignedFamily.marks a)(SignedFamily.full b)(SignedFamily.marks b)).
Proof.
 pose(one:=selected_variable _ _ _ _ raw tags L);pose(two:=selected_variable _ _ _ _ raw' tags' R).
 apply and_intro; eapply ArithmeticEquality.transitivity;[exact(and_left _ _ _ one)|eapply symmetry;exact(and_left _ _ _ two)|
 exact(and_right _ _ _ one)|eapply symmetry;exact(and_right _ _ _ two)].
Qed.
Theorem reflexivity G e W B i A p (resources:SignedSteps.local G e B)
 (joint:derives G(TypingProgram.model(e 3)(e 5)(Succ W)(e 4)))(service:derives G(model W(e 5)(Succ W)))
 (raw:derives G(SignedOriginal.original e))(tags:derives G(SubjectTags.model(Storage.ceiling(e 0))(e 2))):
 derives G(SignedGraft.claim e B(Workspace.price B)(SignedOriginal.key 8 [e 8;e 9;v i;A]
 (SignedOriginal.label e(v i)(v i)A)[p])(v i)(v i)A).
Proof.
 apply(SignedReflexivity.tag8 _ _ _ _ _ _ _ resources joint service).
 intros J f mv a b size L R;rewrite ArithmeticArgumentPruning.unary_rename in L,R.
 pose proof(mv _ raw)as O;unfold SignedOriginal.original in O;rewrite model_rename in O.
 pose proof(mv _ tags)as T;rewrite TagInductionRules.model_ren in T.
 exact(and_left _ _ _ (independent J(SignedFamily.act(rn f)e)(SignedFamily.act(rn f)e)_ a b O T O T L R)).
Qed.
Print Assumptions independent.
Print Assumptions reflexivity.
