(** Scope of the full subject and active labels at the decoded source depth.
    Recurse on physical proof codes. Only tagger-selected typing children are
    inspected; an original conversion uses physical slot zero. *)
From ManuscriptArithmeticElaboration Require Export PassScopeStep.
From ManuscriptArithmeticDecoration Require Import SubjectTags Storage RuleStorage TagPackets TagInductionRules TagInduction.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticModelCarrier ArithmeticHornProofs
 ArithmeticClauseInvariant ArithmeticHornInstanceSyntax ArithmeticSourceTreeInduction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Local Abbreviation rn:=rename_term.
Local Abbreviation inv:=PassScopePacket.template.
Local Abbreviation pkt:=PassScopePacket.packet.
Local Abbreviation ctx e:=(PassScopeStep.resources(e 0)(e 2)(e 3)(e 4)).
Local Abbreviation children e cs js:=(fact(e 1)(Succ(e 0)) Children [cs;codes js]).
Definition depth k i n:=match k,i with product_case,1 | lambda_case,2 =>Succ n |_,_=>n end.

Lemma physical G e c cs k j params js n u v (arity:length params=SubjectTags.fields k)(count:length js=kids k)
 (models:derives G(ctx e))(original:certificate G e)(small:derives G(Le n(e 0)))
 (root:derives G(Eq(pair_term j(pair_term(pair_term(nc(SubjectTags.number k))(codes params))cs))c))
 (src:derives G(source e c j))(ls:derives G(children e cs js))
 (past:derives G(ArithmeticInductionSyntax.before(property inv e)c))
 (nums:forall J f ps,extends G J f->PassScopes.numbers J(rn f(e 3))(rn f(e 4))(rn f n)k
    (TagInduction.registers(rn f j)(map(rn f)params)ps)(rn f u)(rn f v))
 (ask:forall J f i x,extends G J f->In i(TagInduction.selected k)->
 derives J(PassScopePacket.claim(acted f e)x(rn f(nth i js Zero)))->
 derives J(fact(rn f(e 1))(Succ(rn f(e 0)))Tree[x;rn f(nth i js Zero)])->
 derives J(pkt(rn f(e 0))(rn f(e 2))(rn f(e 3))(rn f(e 4))(depth k i(rn f n))x)):
 derives G(pkt(e 0)(e 2)(e 3)(e 4)n c).
Proof.
 eapply(LeafOccurrence.open_node _ _ _ _ _ _ _ _ _ _ arity count original root src ls).
 intros J f act ps regs same bound strict got. rewrite PassScopePacket.packet_ren.
 pose proof(act _ models)as M;rewrite PassScopeStep.resources_ren in M.
 pose proof(act _ past)as history;rewrite ArithmeticInductionSyntax.before_rename,property_rename in history.
 assert (get:forall i,In i(TagInduction.selected k)->
  derives J(pkt(rn f(e 0))(rn f(e 2))(rn f(e 3))(rn f(e 4))(depth k i(rn f n))(nth i ps Zero))).
 { intros i selected. pose (fits:=TagInduction.in_range _ _ selected).
   pose proof(prior _ inv (acted f e)(rn f c)(nth i ps Zero) _ history (strict i fits)(got i fits))as ih;
    rewrite PassScopePacket.value in ih. exact(ask _ _ i _ act selected ih (got i fits)). }
 match type of same with derives _ (Eq ?built ?given)=>
 pose proof(eq_subst J built given (pkt(shift_term(rn f(e 0)))(shift_term(rn f(e 2)))(shift_term(rn f(e 3)))
 (shift_term(rn f(e 4)))(shift_term(rn f n))(Var 0)))as cast end.
 unfold inst in cast;rewrite !PassScopePacket.packet_sub,!instantiate_shift_term in cast.
 apply(cast same). eapply PassScopeStep.build;[exact M|exact bound| |exact(nums J f ps act)|].
 - eapply transitive;[exact(act _ small)|apply PassScopeStep.floor].
 - assert (slot:forall i,In i (TagInduction.selected k)->derives J(pkt(rn f(e 0))(rn f(e 2))(rn f(e 3))(rn f(e 4))
     (depth k i(rn f n))(regs(S (SubjectTags.fields k)+i)))).
   { intros i member;unfold regs;rewrite TagInduction.physical_slot;[exact(get i member)|rewrite length_map;exact arity]. }
   destruct k;cbn[PassScopeStep.siblings];try exact tt.
   all:try split;first [exact(slot 0 ltac:(cbn;auto))|exact(slot 1 ltac:(cbn;auto))|exact(slot 2 ltac:(cbn;auto))].
Qed.

Lemma bigger G e (M:derives G(ctx e)):derives G(Le(e 0)(e 3)).
Proof. eapply transitive;[apply PassScopeStep.floor|]. apply (ArithmeticScopeCarrier.carrier_bound _ _ _ (and_right _ _ _ (and_right _ _ _ M))). Qed.

Local Ltac extract h:=first[exact h|exact(and_left _ _ _ h)|let t:=constr:(and_right _ _ _ h) in extract t].
Local Ltac impossible tag:=
 intros G e c cs models raw root src ls test guards hist forest;rewrite PassScopePacket.value;
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,false_elim;
 eapply (ArithmeticTreeDeductions.unary_distinct _ tag CVar);[discriminate|apply here].
Local Ltac work k u v:=
 intros G e c cs supplied raw root src ls test guards hist forest;rewrite PassScopePacket.value;
 unfold assumptions in supplied;rewrite PassScopeStep.resources_sub in supplied;change (derives G(ctx e))in supplied;
 cbn [ArithmeticCheckerRules.rule_sort ArithmeticCheckerRules.rule_variable ArithmeticCheckerRules.rule_product
 ArithmeticCheckerRules.rule_lambda ArithmeticCheckerRules.rule_application ArithmeticCheckerRules.rule_conversion
 ArithmeticHornProofs.premises make ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas] in guards;
 repeat rewrite ArithmeticHornInstanceSyntax.predicate_inst in guards;
 assert (mdepth:derives G(fact(e 1)(Succ(e 0))Natural[Var 0;Var 2]))by extract guards;
 cbn [judgment rule_code subgoals] in root,src,ls |- *;
 eapply (PassScopePacket.publish _ e _ _ _ _ _ (Var 2));[exact raw|exact mdepth|];
 lazymatch type of root with | derives _ (Eq(pair_term ?j (pair_term(pair_term _ (codes ?params)) _)) _) =>
 lazymatch type of ls with | derives _ (fact _ _ Children [_;codes ?js]) =>
 eapply (physical _ e c cs k j params js (Var 2) u v eq_refl eq_refl supplied raw ltac:(apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ 1 mdepth)) root src ls hist) end end;
 [intros J f ps act|intros J f i x act hit claim tree;destruct i as [|[|[|i]]];first [solve[exfalso;cbn[TagInduction.selected In] in hit;intuition discriminate]|
   eapply(PassScopePacket.read _ (acted f e));[exact claim|exact tree|];
   match goal with |- derives _ (fact _ _ Natural [?d;?n]) =>
     first[exact(ltac:(pose proof(act _ mdepth)as r;rewrite fact_rename in r;exact r))|
       let g:=fresh in assert(g:derives G(fact(e 1)(Succ(e 0))Natural[Var 3;Succ(Var 2)]))by extract guards;
       pose proof(act _ g)as r;rewrite fact_rename in r;exact r] end]].
Local Ltac lift_number e f act supplied raw guards :=
 lazymatch goal with |-derives _ (fact _ _ Natural [?aa;?bb]) =>
 eapply ArithmeticModelCarrier.original_fact;
 [exact(act _ (bigger _ e supplied))|pose proof(act _ raw)as r;unfold certificate in r;rewrite model_rename in r;exact r|
 let r:=fresh in pose proof(act _ supplied)as r;rewrite PassScopeStep.resources_ren in r;exact(and_left _ _ _ (and_right _ _ _ r))|
 match bb with rn f ?v =>
 first[let h:=fresh in assert(h:derives _ (fact(e 1)(Succ(e 0))Natural[Var 4;v]))by extract guards;pose proof(act _ h)as r;rewrite fact_rename in r;exact r|
 let h:=fresh in assert(h:derives _ (fact(e 1)(Succ(e 0))Natural[Var 6;v]))by extract guards;pose proof(act _ h)as r;rewrite fact_rename in r;exact r|
 let h:=fresh in assert(h:derives _ (fact(e 1)(Succ(e 0))Natural[Var 7;v]))by extract guards;pose proof(act _ h)as r;rewrite fact_rename in r;exact r|
 let h:=fresh in assert(h:derives _ (fact(e 1)(Succ(e 0))Natural[Var 8;v]))by extract guards;pose proof(act _ h)as r;rewrite fact_rename in r;exact r] end]
 end.
Lemma cases:rule_cases_with_prior inv (ctx Var).
Proof.
 unfold rule_cases_with_prior;cbn[ArithmeticCheckerRules.rules cases_with_prior all_layouts fst snd].
 repeat split;try exact tt.
 9-16:impossible ERefl.
 1,2:impossible GEmpty.
 - work sort_case (Var 5) Zero. cbn [PassScopes.numbers]. lift_number e f act supplied raw guards.
 - work variable_case (Var 5) Zero. split;[lift_number e f act supplied raw guards|].
   apply(act _ (and_left _ _ _ test)).
 - work product_case (Var 8)(Var 9). split;lift_number e f act supplied raw guards.
 - work lambda_case (Var 9)(Var 10). split;lift_number e f act supplied raw guards.
 - work application_case Zero Zero. exact tt.
 - work conversion_case Zero Zero. exact tt.
Qed.
Definition env Q R H V S i:=nth i [Q;R;H;V;S] Zero.
Theorem from_tree G Q R H V S c d D t A n (original:derives G(model Q R(Succ Q)))
 (models:derives G(PassScopeStep.resources Q H V S))
 (src:derives G(fact R(Succ Q)Tree[c;tj d D t A])) (depth_value:derives G(fact R(Succ Q)Natural[d;n])):
 derives G(pkt Q H V S n c).
Proof.
 pose(e:=env Q R H V S). assert (ambient:assumptions G (ctx Var) e) by
 (unfold assumptions;rewrite PassScopeStep.resources_sub;exact models).
 pose proof(tree_with_prior G inv (ctx Var)e c _ PassScopePacket.bounded_template cases ambient original src)as claim;
 rewrite PassScopePacket.value in claim. exact(PassScopePacket.read G e c d D t A n claim src depth_value).
Qed.
Print Assumptions physical.
Print Assumptions cases.
Print Assumptions from_tree.
