(** The initial, uncompressed original proof code bounds both head and peak
    on the exact full/label pair. The same pair also carries its scope rows. *)
From ManuscriptArithmeticElaboration Require Export SourceCapStep.
From ManuscriptArithmeticElaboration Require PassScopeInduction PassDepth.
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
Local Abbreviation inv:=SourceCapPacket.template.
Local Abbreviation pkt:=SourceCapPacket.packet.
Local Abbreviation ctx:=SourceCapPacket.resources.
Local Abbreviation children e cs js:=(fact(e 1)(Succ(e 0)) Children [cs;codes js]).
Local Abbreviation depth:=PassScopeInduction.depth.

Lemma physical G e c cs k j params js n u v (arity:length params=SubjectTags.fields k)(count:length js=kids k)
 (models:derives G(ctx e))(original:certificate G e)(small:derives G(Le n(e 0)))
 (root:derives G(Eq(pair_term j(pair_term(pair_term(nc(SubjectTags.number k))(codes params))cs))c))
 (src:derives G(source e c j))(ls:derives G(children e cs js))
 (cap:derives G(Le c(e 7)))
 (past:derives G(ArithmeticInductionSyntax.before(property inv e)c))
 (nums:forall J f ps,extends G J f->PassScopes.numbers J(rn f(e 3))(rn f(e 4))(rn f n)k
    (TagInduction.registers(rn f j)(map(rn f)params)ps)(rn f u)(rn f v))
 (ask:forall J f i x,extends G J f->In i(TagInduction.selected k)->
 derives J(Le x(rn f(e 7)))->
 derives J(SourceCapPacket.claim(acted f e)x(rn f(nth i js Zero)))->
 derives J(fact(rn f(e 1))(Succ(rn f(e 0)))Tree[x;rn f(nth i js Zero)])->
 derives J(pkt(acted f e)(depth k i(rn f n))x)):
 derives G(pkt e n c).
Proof.
 eapply(LeafOccurrence.open_node _ _ _ _ _ _ _ _ _ _ arity count original root src ls).
 intros J f act ps regs same bound strict got. rewrite SourceCapPacket.packet_ren.
 pose proof(act _ models)as M;rewrite SourceCapPacket.resources_ren in M.
 pose proof(act _ past)as history;rewrite ArithmeticInductionSyntax.before_rename,property_rename in history.
 assert (get:forall i,In i(TagInduction.selected k)->
  derives J(pkt(acted f e)(depth k i(rn f n))(nth i ps Zero))).
 { intros i selected. pose (fits:=TagInduction.in_range _ _ selected).
   pose proof(prior _ inv (acted f e)(rn f c)(nth i ps Zero) _ history (strict i fits)(got i fits))as ih;
    rewrite SourceCapPacket.value in ih. exact(ask _ _ i _ act selected (transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ (strict i fits))(act _ cap)) ih (got i fits)). }
 eapply SourceCapPacket.retarget;[exact same|].
 eapply SourceCapStep.build;[exact M|eapply left_equality;[apply symmetry;exact same|exact(act _ cap)]| |exact(nums J f ps act)|].
 - eapply transitive;[exact(act _ small)|apply PassScopeStep.floor].
 - assert (slot:forall i,In i (TagInduction.selected k)->derives J(pkt(acted f e)
     (depth k i(rn f n))(regs(S (SubjectTags.fields k)+i)))).
   { intros i member;unfold regs;rewrite TagInduction.physical_slot;[exact(get i member)|rewrite length_map;exact arity]. }
   destruct k;cbn[SourceCapStep.siblings];try exact tt.
   all:try split;first [exact(slot 0 ltac:(cbn;auto))|exact(slot 1 ltac:(cbn;auto))|exact(slot 2 ltac:(cbn;auto))].
Qed.

Lemma bigger G e (M:derives G(ctx e)):derives G(Le(e 0)(e 3)).
Proof. exact(PassScopeInduction.bigger _ e (and_left _ _ _ M)). Qed.

Local Ltac extract h:=first[exact h|exact(and_left _ _ _ h)|let t:=constr:(and_right _ _ _ h) in extract t].
Local Ltac impossible tag:=
 intros G e c cs models raw root src ls test guards hist forest;rewrite SourceCapPacket.value;
 apply imp_intro,ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,false_elim;
 eapply (ArithmeticTreeDeductions.unary_distinct _ tag CVar);[discriminate|apply here].
Local Ltac work k u v:=
 intros G e c cs supplied raw root src ls test guards hist forest;rewrite SourceCapPacket.value;
 unfold assumptions in supplied;rewrite SourceCapPacket.resources_sub in supplied;change (derives G(ctx e))in supplied;
 cbn [ArithmeticCheckerRules.rule_sort ArithmeticCheckerRules.rule_variable ArithmeticCheckerRules.rule_product
 ArithmeticCheckerRules.rule_lambda ArithmeticCheckerRules.rule_application ArithmeticCheckerRules.rule_conversion
 ArithmeticHornProofs.premises make ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas] in guards;
 repeat rewrite ArithmeticHornInstanceSyntax.predicate_inst in guards;
 assert (mdepth:derives G(fact(e 1)(Succ(e 0))Natural[Var 0;Var 2]))by extract guards;
 cbn [judgment rule_code subgoals] in root,src,ls |- *;
 apply imp_intro; eapply (SourceCapPacket.publish _ e _ _ _ _ _ (Var 2));[apply under;exact raw|apply under;exact mdepth|];
 lazymatch type of root with | derives _ (Eq(pair_term ?j (pair_term(pair_term _ (codes ?params)) _)) _) =>
 lazymatch type of ls with | derives _ (fact _ _ Children [_;codes ?js]) =>
 eapply (physical _ e c cs k j params js (Var 2) u v eq_refl eq_refl
 ltac:(apply under;exact supplied) ltac:(apply under;exact raw)
 ltac:(apply under,ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ _ _ 1 mdepth))
 ltac:(apply under;exact root) ltac:(apply under;exact src) ltac:(apply under;exact ls)
 ltac:(apply here) ltac:(apply under;exact hist)) end end;
 [intros J f ps older;pose(act:=fun F (p:derives G F)=>older _ (under _ _ _ p))|
 intros J f i x older hit xcap claim tree;pose(act:=fun F (p:derives G F)=>older _ (under _ _ _ p));destruct i as [|[|[|i]]];first [solve[exfalso;cbn[TagInduction.selected In] in hit;intuition discriminate]|
   eapply(SourceCapPacket.read _ (acted f e));[exact claim|exact xcap|exact tree|];
   match goal with |- derives _ (fact _ _ Natural [?d;?n]) =>
     first[exact(ltac:(pose proof(act _ mdepth)as r;rewrite fact_rename in r;exact r))|
       let g:=fresh in assert(g:derives G(fact(e 1)(Succ(e 0))Natural[Var 3;Succ(Var 2)]))by extract guards;
       pose proof(act _ g)as r;rewrite fact_rename in r;exact r] end]].
Local Ltac lift_number e f act supplied raw guards :=
 lazymatch goal with |-derives _ (fact _ _ Natural [?aa;?bb]) =>
 eapply ArithmeticModelCarrier.original_fact;
 [exact(act _ (bigger _ e supplied))|pose proof(act _ raw)as r;unfold certificate in r;rewrite model_rename in r;exact r|
 let r:=fresh in pose proof(act _ supplied)as r;rewrite SourceCapPacket.resources_ren in r;exact(and_left _ _ _ (and_right _ _ _ (and_left _ _ _ r)))|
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

Definition env Q R H W S V D C i:=nth i [Q;R;H;W;S;V;D;C] Zero.
Theorem from_tree G Q R H W S V D c d ctx t A n
 (raw:derives G(model Q R(Succ Q)))(models:derives G(SourceCapPacket.resources(env Q R H W S V D c)))
 (source:derives G(fact R(Succ Q)Tree[c;tj d ctx t A]))(level:derives G(fact R(Succ Q)Natural[d;n])):
 derives G(pkt(env Q R H W S V D c)n c).
Proof.
 pose(e:=env Q R H W S V D c).
 assert(ambient:assumptions G (SourceCapPacket.resources Var)e)by
 (unfold assumptions;rewrite SourceCapPacket.resources_sub;exact models).
 pose proof(tree_with_prior G inv (SourceCapPacket.resources Var)e c _ SourceCapPacket.small cases ambient raw source)as h.
 rewrite SourceCapPacket.value in h.
 exact(SourceCapPacket.read G e c d ctx t A n h (reflexive G c) source level).
Qed.
Print Assumptions cases.
Print Assumptions from_tree.
