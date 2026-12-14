(** At an arbitrary reached retained-binder site, an original lookup
    supplies both the actual substitution of its classifier and a read
    to normal form. No operator/classifier reading is an input. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticCapturedBinderRows
 ArithmeticTypedSourceLeafPackets ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticDevelopedDeclarationRead
 ArithmeticDevelopedDeclarationLookup ArithmeticDevelopedDeclarationIndex ArithmeticDevelopedDeclarationMethods ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetLambdaPath
 ArithmeticFusedSymbolicSiteGraph ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticCapturedBetaEndpoint ArithmeticCapturedApplicationOrigin ArithmeticDevelopedDeclarationLift ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicDeclarationMap
 ArithmeticFusedPathDeclaration ArithmeticFusedPathDeclarationSelected ArithmeticFusedPathDeclarationOlder ArithmeticFusedPathDeclarationOlderMap ArithmeticFusedSymbolicOffsetRoot
 ArithmeticParallelPassObservation ArithmeticProjectedRawInput ArithmeticFusedHigherSweepWorker ArithmeticTermTowerBounds ArithmeticProjectedBinderBudget.
Module ArithmeticDevelopedDeclarationPath.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose. Local Abbreviation out:=ArithmeticDevelopedDeclarationRead.output. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation get Q C i X:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[C;i;X]). Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config.
Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point. Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation age:=ArithmeticFusedSymbolicVariableDepth.depth. Local Abbreviation fresh:=ArithmeticFusedSymbolicDeclarationMap.mapped.
Local Abbreviation sel:=ArithmeticFusedPathDeclarationSelected.tracked. Local Abbreviation older:=ArithmeticFusedPathDeclarationOlderMap.tracked.
Local Abbreviation site:=ArithmeticFusedSymbolicOffsetSite.site. Local Abbreviation path:=ArithmeticFusedSymbolicSiteGraph.path. Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex.
Local Abbreviation methods:=ArithmeticDevelopedDeclarationMethods.methods.
Local Ltac field h:=first [exact h|exact(and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h)in field z].
Local Ltac lift m h law:=let v:=fresh in pose proof(m _ h)as v;rewrite law in v;exact v.
Definition later G n k u X Z J f (go:out G n k u X Z)(m:mv G J f):out J(rn f n)(rn f k)(rn f u)(rn f X)(rename_formula f Z).
Proof. intros K g P x d V more mp rd;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in rd;exact(go _ _ P x d V(join _ _ _ _ _ m more)mp rd). Qed.
Definition at_maps G Q F T A H T1 A1 budget r n k C D u V i X Z (ready:derives G(cfg Q F T A budget r))(dt:derives G(age(r 0)k n))
 (formed:derives G(wf(dst F T A)n D))(entry:derives G(pt Q F r n k C D u V))(small:derives G(ArithmeticTypingOffsetSetup.conditions H))(room:derives G(Le n(O.amount H)))
 (before:derives G(fresh Q H n k u C D))(at_cut:derives G(sel Q F(r 3)k C))(after:derives G(older Q F(r 0)k C D))
 (su:ArithmeticProjectedRawInput.scoped G n u)(lk:derives G(get Q C i X))(go:methods G(dst H T1 A1)n k u X Z):derives G Z.
Proof.
 eapply(ArithmeticDevelopedDeclarationIndex.lookup G Q k C i X Z lk);intros J f mode index move test found.
 pose(P:=rename_parameters f Q);pose(E:=O.rename_parameters f F);pose(w:=ren f r).
 pose proof(move _ ready)as rr;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rr.
 pose proof(move _ small)as m;rewrite ArithmeticTypingOffsetSetup.conditions_rename in m.
 pose(target:=and_left _ _ _ (and_right _ _ _ rr)). pose(su0:=ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ move su).
 destruct mode.
 - eapply(ArithmeticDevelopedDeclarationLookup.from_map J P (O.rename_parameters f H)(rn f n)(rn f k)(rn f u)(rn f C)(rn f D)index(rn f X)_ m(move _ room)
 ltac:(lift move before ArithmeticFusedSymbolicDeclarationMap.mapped_ren)test found).
 intros K g raw d W more row0 _;repeat rewrite rename_term_comp in row0;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite ArithmeticDevelopedDeclarationLift.composed in row0;exact(fst go K _ raw d W(join _ _ _ _ _ move more)row0).
 - eapply(ArithmeticDevelopedDeclarationRead.selected_origin J P E(rn f T)(rn f A)(rn f budget)w(rn f n)(rn f k)(rn f C)(rn f D)(rn f u)(rn f V)(rn f X)_
 rr (move _ dt)ltac:(lift move entry ArithmeticFusedSymbolicOffsetEvidence.point_ren)ltac:(lift move at_cut ArithmeticFusedPathDeclarationSelected.tracked_ren)found su0).
   intros K V0 mk nf0 compute;exact(snd go J f K V0 move mk nf0 compute).
 - pose proof(move _ formed)as fw;unfold wf in fw;rewrite ArithmeticNormalizedFacts.fact_rename in fw.
   eapply(ArithmeticDevelopedDeclarationRead.older_origin J P E(rn f T)(rn f A)(rn f budget)w(rn f n)(rn f k)(rn f C)(rn f D)(rn f u)index(rn f X)_
 rr(move _ dt)fw ltac:(lift move after ArithmeticFusedPathDeclarationOlderMap.tracked_ren)test found su0 (snd(ArithmeticDevelopedDeclarationMethods.later _ _ _ _ _ _ _ _ _ go move))).
Qed.
Theorem at_lookup_in G Q F T A H T1 A1 budget r p q root s D i X Z (ready:derives G(cfg Q F T A budget r))(fr:derives G(ArithmeticParallelPassObservation.frame p))
 (base:derives G(site Q F r(root 0)(root 2)(root 1)(r 1)(root 3)))(zero_cut:derives G(Eq(root 2)Zero))(root_ctx:derives G(Eq(root 1)(binary GExtend(r 1)(r 3))))
 (hit:derives G(path Q p q(vertex root(r 1))s D))(formed:derives G(wf(dst F T A)(s 0)D))(small:derives G(ArithmeticTypingOffsetSetup.conditions H))(pay:derives G(Le(s 0)(O.amount H)))
 (m0:derives G(fresh Q H(s 0)(s 2)(s 3)(s 1)D))
 (lk:derives G(get Q(s 1)i X))(go:methods G(dst H T1 A1)(s 0)(s 2)(s 3)X Z):derives G Z.
Proof.
 pose(site0:=ArithmeticFusedSymbolicOffsetLambdaPath.travel _ _ _ _ _ _ _ _ _ _ _ _ _ ready fr base hit).
 pose(age0:=and_left _ _ _ site0). pose(ev:=imp_elim _ _ _ (and_right _ _ _ (and_right _ _ _ site0))formed).
 pose(m1:=ArithmeticFusedPathDeclarationSelected.travel _ _ _ _ _ _ _ _ _ _ _ _ _ ready zero_cut root_ctx hit).
 pose(m2:=ArithmeticFusedPathDeclarationOlder.travel _ _ _ _ _ _ _ _ _ _ _ _ ready fr base zero_cut root_ctx hit).
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact ev|];intros J f V move pt0.
 pose proof(move _ ready)as rr;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rr.
 pose(P:=rename_parameters f Q);pose(E:=O.rename_parameters f F);pose(w:=ren f s).
 pose(K:=dst E(rn f T)(rn f A)).
 pose(norm:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pt0))).
 eapply(ArithmeticFusedHigherSweepWorker.scoped J K(w 0)(w 3)_ (and_left _ _ _ (and_right _ _ _ rr))norm);intros L g more scope.
 rewrite ArithmeticDomainSyntax.rename_formula_comp. pose(merged:=join _ _ _ _ _ move more).
 pose proof(more _ pt0)as v;rewrite ArithmeticFusedSymbolicOffsetEvidence.point_ren in v.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp,ArithmeticDevelopedDeclarationLift.composed in v.
 unfold ArithmeticFusedSymbolicOffsetEvidence.point,ren,ArithmeticParallelPassObservation.ren in v.
 repeat rewrite rename_term_comp in v.
 pose proof(merged _ formed)as fw;unfold wf in fw;rewrite ArithmeticNormalizedFacts.fact_rename in fw.
 eapply(at_maps L(rename_parameters _ Q)(O.rename_parameters _ F)_ _ (O.rename_parameters _ H)_ _ _ (ren _ r)_ _ _ _ _ (rn g V)_ _ _
 ltac:(lift merged ready ArithmeticFusedSymbolicOffsetSite.config_ren)(merged _ age0)fw v ltac:(lift merged small ArithmeticTypingOffsetSetup.conditions_rename)(merged _ pay)
 ltac:(lift merged m0 ArithmeticFusedSymbolicDeclarationMap.mapped_ren)ltac:(lift merged m1 ArithmeticFusedPathDeclarationSelected.tracked_ren)
 ltac:(lift merged m2 ArithmeticFusedPathDeclarationOlderMap.tracked_ren) ltac:(unfold w,ren,ArithmeticParallelPassObservation.ren in scope;rewrite !rename_term_comp in scope;exact scope) ltac:(lift merged lk fact_rename)(ArithmeticDevelopedDeclarationMethods.later _ _ _ _ _ _ _ _ _ go merged)).
Qed.
Theorem at_lookup_with G Q F T A budget r p q root s D i X Z (ready:derives G(cfg Q F T A budget r))(fr:derives G(ArithmeticParallelPassObservation.frame p))
 (base:derives G(site Q F r(root 0)(root 2)(root 1)(r 1)(root 3)))(zero_cut:derives G(Eq(root 2)Zero))(root_ctx:derives G(Eq(root 1)(binary GExtend(r 1)(r 3))))
 (hit:derives G(path Q p q(vertex root(r 1))s D))(formed:derives G(wf(dst F T A)(s 0)D))(bn:derives G(Le(s 0)(normal_bound Q)))
 (lk:derives G(get Q(s 1)i X))(go:methods G(dst F T A)(s 0)(s 2)(s 3)X Z):derives G Z.
Proof.
 pose(m0:=imp_elim _ _ _ (ArithmeticFusedPathDeclaration.travel _ _ _ _ _ _ _ _ _ _ _ _ _ ready fr base zero_cut hit)formed).
 pose(alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready))).
 assert(pay:derives G(Le(s 0)(O.amount F))) by (eapply transitive;[exact bn|eapply transitive;[field ready|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|field alloc]]]).
 exact(at_lookup_in G Q F T A F T A budget r p q root s D i X Z ready fr base zero_cut root_ctx hit formed (and_left _ _ _ alloc)pay m0 lk go).
Qed.
Theorem at_lookup G Q F T A budget r p q root s D i X Z (ready:derives G(cfg Q F T A budget r))(fr:derives G(ArithmeticParallelPassObservation.frame p))
 (base:derives G(site Q F r(root 0)(root 2)(root 1)(r 1)(root 3)))(zero_cut:derives G(Eq(root 2)Zero))(root_ctx:derives G(Eq(root 1)(binary GExtend(r 1)(r 3))))
 (hit:derives G(path Q p q(vertex root(r 1))s D))(formed:derives G(wf(dst F T A)(s 0)D))(bn:derives G(Le(s 0)(normal_bound Q)))
 (lk:derives G(get Q(s 1)i X))(go:out G(s 0)(s 2)(s 3)X Z):derives G Z.
Proof. eapply(at_lookup_with _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ready fr base zero_cut root_ctx hit formed bn lk).
 exact(ArithmeticDevelopedDeclarationMethods.any _ _ _ _ _ _ _ (and_left _ _ _ (and_right _ _ _ ready))go). Qed.
End ArithmeticDevelopedDeclarationPath.
Print Assumptions ArithmeticDevelopedDeclarationPath.at_lookup.
