(** A retained declaration can be resolved against a classifier computed
    in the target checker. Source lookup and source typing stay in the
    physical checker, including below freshly retained binders. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceLeafPackets ArithmeticTypedSourceTransfer
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticTypingOffsetSetup ArithmeticTypingOffsetOrigin ArithmeticOffsetSubstitutionSetup
 ArithmeticFusedPathDeclarationGap ArithmeticFusedPathDeclarationSelected ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetSite
 ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetLambdaPath ArithmeticFusedSymbolicSiteGraph ArithmeticFusedSymbolicVariableDepth
 ArithmeticFusedSymbolicFreshLookup ArithmeticCapturedBinderRows ArithmeticProjectedBinderOffsets ArithmeticProjectedBinderWeakening
 ArithmeticSelectedDeclarationTransport ArithmeticTypedSourcePackets ArithmeticNormalReadIdentity ArithmeticNormalOffsetTransfer ArithmeticFactTransport ArithmeticParallelPassObservation ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticFusedPathDeclarationOperand ArithmeticFusedPathDeclaration ArithmeticFusedSymbolicDeclarationMap
 ArithmeticFusedSymbolicDeclarationPackage ArithmeticFusedSymbolicDeclarationOrigin ArithmeticFusedSymbolicDeclarationRead ArithmeticFusedPathDeclarationOlderMap ArithmeticFusedPathDeclarationOlder ArithmeticTermTowerBounds.
Module ArithmeticFusedPathDeclarationChildLookup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module M:=ArithmeticFusedPathDeclarationOlderMap.ArithmeticFusedPathDeclarationOlderMap.
Module U:=ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point.
Local Abbreviation site:=ArithmeticFusedSymbolicOffsetSite.site. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation ext:=(binary GExtend).
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame. Local Abbreviation path:=ArithmeticFusedSymbolicSiteGraph.path.
Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset. Local Abbreviation depth:=ArithmeticFusedSymbolicVariableDepth.depth.
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation typed:=ArithmeticProjectedBinderWeakening.typed.
Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf. Local Abbreviation get Q C i T:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[C;i;T]).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let rest:=constr:(and_right _ _ _ h) in field rest].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].

Theorem below G Q F T A budget r p q root D0 s D i X x h V
 (ready:derives G(cfg Q F T A budget r))
 (fr:derives G(frame p))(base:derives G(site Q F r(root 0)(root 2)(root 1)D0(root 3)))
 (zero_cut:derives G(Eq(root 2)Zero))(hit:derives G(path Q p q(vertex root D0)s D))(formed:derives G(wf (dst F T A)(s 0)D))
 (room:derives G(Le(s 0)(O.amount F)))(before:derives G(Le(Succ i)(s 2)))(lookup:derives G(get Q(s 1)i X))(classifier:derives G(row(dst F T A)(s 0)(s 2)(s 3)X x h V)):
 derives G(get (dst F T A)D i V).
Proof.
 pose (guard:=ArithmeticFusedPathDeclaration.travel _ _ _ _ _ _ _ _ _ _ _ _ _ ready fr base zero_cut hit).
 pose (alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready))).
 pose(map0:=imp_elim _ _ _ guard formed).
 pose(pack:=ArithmeticFusedSymbolicDeclarationMap.at_index _ _ _ _ _ _ _ _ _ _ map0 before lookup).
 eapply ArithmeticFusedSymbolicDeclarationPackage.open0;[exact pack|];intros J f w move pt0;rewrite fact_rename.
 pose proof(move _ (and_left _ _ _ alloc))as mm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mm.
 pose proof(move _ classifier)as rr;rewrite ArithmeticCapturedBinderRows.row_ren in rr.
 pose(loc:=and_left _ _ _ pt0). pose(d:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ (and_left _ _ _ (and_right _ _ _ loc))).
 pose(eq0:=ArithmeticFusedSymbolicDeclarationOrigin.read J(O.rename_parameters f F)w(w 7)(rn f(s 0))(rn f(s 2))(rn f(s 3))(rn f X)(w 8)(rn f x)(rn f h)(rn f V)mm (transitive _ _ _ _ d (move _ room))loc rr).
 eapply ArithmeticFactTransport.transport;[|exact(and_right _ _ _ pt0)];eqs.
Qed.
Definition at_point G Q F T A budget r n j C D u V X x h y (ready:derives G(cfg Q F T A budget r))
 (age:derives G(depth(r 0)j n))(entry:derives G(pt Q F r n j C D u V))
 (tracked:derives G(ArithmeticFusedPathDeclarationSelected.tracked Q F(r 3)j C))(lk:derives G(get Q C j X))(op:derives G(row(dst F T A)n j u X x h y)):
 derives G(typed(dst F T A)n D u y).
Proof.
 pose(m:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready)))).
 pose(orig:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ready))))).
 pose(first:=and_right _ _ _ (and_right _ _ _ (and_left _ _ _ entry))).
 pose(last:=ArithmeticFusedPathDeclarationSelected.at_lookup _ _ _ _ _ _ _ tracked lk).
 pose(scope:=ArithmeticFusedPathDeclarationSelected.scope_root _ _ _ _ _ _ _ ready).
 pose(b:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Lookup[C;j;X]1 lk)).
 pose(limit:=ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticFusedPathDeclarationSelected.source_room _ _ _ _ _ _ _ _ ready b)).
 pose(eq:=ArithmeticFusedPathDeclarationGap.cancel G F(r 0)j(r 3)V X(syntax_bound(dst F T A))(syntax_table(dst F T A))u x
 m (original_model _ _ (and_left _ _ _ (and_right _ _ _ ready))) limit scope first last (and_left _ _ _ op)).
 pose(nf0:=ArithmeticFusedPathDeclarationOperand.normal G F(r 0)j(r 3)V m (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ orig)))scope (ArithmeticCallBounds.forget_successor _ _ _ limit)first).
 assert(nf:derives G(norm(dst F T A)n V)) by (eapply ArithmeticFactTransport.transport;[|exact nf0];eqs).
 assert(read0:derives G(ArithmeticTypedSourcePackets.read(dst F T A)n V h y)) by (eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ op)];eqs).
 pose(end0:=ArithmeticNormalReadIdentity.readback_identity G true _ _ _ _ n V h y (normal_model _ _ (and_left _ _ _ (and_right _ _ _ ready)))nf read0).
 pose(value:=and_right _ _ _ (and_right _ _ _ entry)).
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ value)];eqs|exact (and_right _ _ _ value)].
Qed.

Theorem selected G Q F T A budget r p q root D0 s D X x h y
 (ready:derives G(cfg Q F T A budget r))(fr:derives G(frame p))
 (base:derives G(site Q F r(root 0)(root 2)(root 1)D0(root 3)))(zero_cut:derives G(Eq(root 2)Zero))
 (root_ctx:derives G(Eq(root 1)(ext(r 1)(r 3))))(hit:derives G(path Q p q(vertex root D0)s D))(formed:derives G(wf(dst F T A)(s 0)D))
 (lk:derives G(get Q(s 1)(s 2)X))(op:derives G(row(dst F T A)(s 0)(s 2)(s 3)X x h y)):
 derives G(typed(dst F T A)(s 0)D(s 3)y).
Proof.
 pose (at0:=ArithmeticFusedSymbolicOffsetLambdaPath.travel _ _ _ _ _ _ _ _ _ _ _ _ _ ready fr base hit).
 pose (mark:=ArithmeticFusedPathDeclarationSelected.travel _ _ _ _ _ _ _ _ _ _ _ _ _ ready zero_cut root_ctx hit).
 pose(ev:=imp_elim _ _ _ (and_right _ _ _ (and_right _ _ _ at0))formed).
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact ev|].
 intros J f V move pt0;rewrite ArithmeticProjectedBinderWeakening.typed_ren.
 pose proof(move _ ready) as rr;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rr.
 pose proof(move _ at0) as pp;rewrite ArithmeticFusedSymbolicOffsetSite.site_ren in pp.
 pose proof(move _ mark) as mm;rewrite ArithmeticFusedPathDeclarationSelected.tracked_ren in mm.
 pose proof(move _ lk) as pre;rewrite fact_rename in pre.
 pose proof(move _ op) as obs;rewrite ArithmeticCapturedBinderRows.row_ren in obs.
 exact (at_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ rr (and_left _ _ _ pp) pt0 mm pre obs).
Qed.
Theorem older G Q F T A budget r p q root s D i X x h y
 (ready:derives G(cfg Q F T A budget r))(fr:derives G(frame p))
 (base:derives G(site Q F r(root 0)(root 2)(root 1)(r 1)(root 3)))(zero_cut:derives G(Eq(root 2)Zero))
 (root_ctx:derives G(Eq(root 1)(ext(r 1)(r 3))))(hit:derives G(path Q p q(vertex root(r 1))s D))(formed:derives G(wf(dst F T A)(s 0)D))
 (above:derives G(Le(s 2)i))(lk:derives G(get Q(s 1)(Succ i)X))(obs:derives G(row(dst F T A)(s 0)(s 2)(s 3)X x h y)):
 derives G(get(dst F T A)D i y).
Proof.
 pose(tr:=ArithmeticFusedPathDeclarationOlder.travel _ _ _ _ _ _ _ _ _ _ _ _ ready fr base zero_cut root_ctx hit).
 pose(boxed:=M.at_lookup _ _ _ _ _ _ _ _ _ tr above lk).
 pose(ib:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Lookup[s 1;Succ i;X]1 lk)).
 pose(jb:=transitive _ _ _ _ above (ArithmeticCallBounds.forget_successor _ _ _ ib)).
 pose(room:=ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticFusedPathDeclarationSelected.source_room _ _ _ _ _ _ _ _ ready jb)).
 eapply M.open0;[exact boxed|];intros J f a V move w;rewrite fact_rename.
 pose proof(move _ ready)as rr;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rr.
 pose(mm:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rr)))).
 pose proof(move _ formed)as fw;unfold wf in fw;rewrite ArithmeticNormalizedFacts.fact_rename in fw.
 pose proof(move _ obs)as cc;rewrite ArithmeticCapturedBinderRows.row_ren in cc.
 pose(P:=rename_parameters f Q). pose(H:=O.rename_parameters f F). pose(v:=ren f s). pose(Z:=dst H(rn f T)(rn f A)).
 pose(sc:=and_left _ _ _ w). pose(first:=and_left _ _ _ (and_right _ _ _ w)).
 pose(last:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ w))). pose(get0:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ w))).
 pose(eq:=ArithmeticFusedPathDeclarationGap.cancel J H(rn f(r 0))(v 2)a V(rn f X)(syntax_bound Z)(syntax_table Z)(v 3)(rn f x)
 mm (original_model _ _ (and_left _ _ _ (and_right _ _ _ rr)))(move _ room)sc first last(and_left _ _ _ cc)).
 assert (read:derives J(ArithmeticTypedSourcePackets.read Z(v 0)V(rn f h)(rn f y))) by (eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ cc)];eqs).
 pose(end0:=ArithmeticFusedSymbolicDeclarationRead.identity J Z(v 0)(rn f D)(rn f i)V(rn f h)(rn f y)(and_left _ _ _ (and_right _ _ _ rr))fw get0 read).
 eapply ArithmeticFactTransport.transport;[|exact get0];eqs.
Qed.
End ArithmeticFusedPathDeclarationChildLookup.
Print Assumptions ArithmeticFusedPathDeclarationChildLookup.below.
Print Assumptions ArithmeticFusedPathDeclarationChildLookup.selected.
Print Assumptions ArithmeticFusedPathDeclarationChildLookup.older.
