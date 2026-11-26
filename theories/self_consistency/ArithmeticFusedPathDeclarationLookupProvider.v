(** Compute a selected declaration even when the current source
    derivation has never inspected it. A compact independent observer
    records the lookup along the actual physical path. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticSourceModelWitnesses ArithmeticTypedModelSyntax ArithmeticSourceStageSelection ArithmeticTypedSourceTransfer
 ArithmeticContextLookupComplete ArithmeticContextLookupModelSyntax ArithmeticTypedSourceCanonicalGrade ArithmeticFusedContextRecovery ArithmeticOriginalModelExistence ArithmeticStructuralCallBounds ArithmeticCallSyntax
 ArithmeticSuccessorDeductions ArithmeticTermTowerBounds ArithmeticDiscreteOrder ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticPrefixRules
 ArithmeticFusedPathDeclarationSelected ArithmeticFusedPathDeclarationAllocation ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationSourcePrefix
 ArithmeticFusedSymbolicSiteGraph ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicSiteStep ArithmeticFusedSymbolicPathInvariant ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicTargetWindow
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetModels ArithmeticFusedSymbolicFreshLookup ArithmeticFactTransport ArithmeticNormalizedProgram ArithmeticTypingOffsetOrigin ArithmeticClauseFormula ArithmeticDomainSyntax.
Module ArithmeticFusedPathDeclarationLookupProvider.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Module M:=ArithmeticFusedPathDeclarationSelected.ArithmeticFusedPathDeclarationSelected. Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters. Module H:=ArithmeticFusedPathDeclarationHead.ArithmeticFusedPathDeclarationHead.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config.
Local Abbreviation xt:=(binary GExtend). Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex. Local Abbreviation path:=ArithmeticFusedSymbolicSiteGraph.path.
Local Abbreviation compact:=ArithmeticTypedSourceCanonicalGrade.compact. Local Abbreviation query_limit:=ArithmeticTypedSourceCanonicalGrade.query_limit.
Local Abbreviation offset:=ArithmeticContextLookupModelSyntax.offset_limit. Local Abbreviation cert:=ArithmeticContextLookupComplete.certificate.
Local Abbreviation get Q C k U:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[C;k;U]).
Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide. Local Abbreviation it:=iterate. Local Abbreviation inst:=ArithmeticTypedModelSyntax.instance.
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac field h:=first[exact h|exact(and_left _ _ _ h)|let e:=constr:(and_right _ _ _ h)in field e].
Local Ltac take m h law:=let e:=fresh in pose proof(m _ h)as e;rewrite law in e;exact e.
Local Opaque iterate.
Definition scope_lookup G K B T W R n C i (m:derives G(model B T(Succ B)))(mp:derives G(model W R(Succ W)))
 (ctx:derives G(fact T(Succ B)Context[n;C]))(bn:derives G(Le n K))(bc:derives G(Le C K))(cap:derives G(Le(it 177 K)W))(ix:derives G(Le(Succ i)n)):
 derives G(cert(offset(compact K))W R C i).
Proof.
 assert(bounds:derives G(Le(invoke Context[n;C])(query_limit K)))by(repeat first[apply reflexive|exact bn|exact bc|apply ArithmeticStructuralCallBounds.pair_monotone]).
 pose(cost:=transitive _ _ _ _ (ArithmeticTypedSourceCanonicalGrade.workspace_tower _ _ )cap).
 eapply ex_elim;[exact(ArithmeticOriginalModelExistence.exists_model G(compact K)(Succ(compact K)))|].
 match goal with |-derives (?U::?J) _=>pose(g:=ArithmeticSourceModelWitnesses.under_binder G U);pose(sm:=and_right _ _ _ (here J U))end.
 pose proof(g _ cost)as paid;cbn[rename_formula]in paid;unfold ArithmeticTypedSourceCanonicalGrade.workspace in paid;rewrite ArithmeticContextLookupModelSyntax.completion_limit_rename in paid.
 pose proof(g _ bounds)as size;cbn[rename_formula]in size;rewrite ArithmeticCallSyntax.invoke_rename in size.
 unfold shift_formula;rewrite ArithmeticContextLookupComplete.certificate_rename,ArithmeticContextLookupModelSyntax.offset_limit_rename.
 eapply ArithmeticContextLookupComplete.complete;[exact sm|take g mp model_rename|exact paid| |exact(g _ ix)].
 eapply ArithmeticFusedContextRecovery.recover;[take g m model_rename|exact sm| |take g ctx fact_rename|exact size].
 unfold shift_term,compact;rewrite ArithmeticFusedContextRecovery.capacity_rename;apply reflexive.
Qed.
Theorem track_in G Q X F T A budget r p q root D0 s D (ready:derives G(cfg X F T A budget r))(cover:derives G(Le(syntax_bound Q)(syntax_bound X)))
 (cut:derives G(Eq(root 2)Zero))(context:derives G(Eq(root 1)(xt(r 1)(r 3))))(hit:derives G(path Q p q(vertex root D0)s D)):
 derives G(M.tracked X F(r 3)(s 2)(s 1)).
Proof.
 rewrite <-(M.eval0 X F(r 3)D s);eapply(ArithmeticFusedSymbolicPathInvariant.travel G Q p q root D0 s D(M.template X F(r 3))Var).
 - apply M.bounded_tracked.
 - rewrite M.eval0;eapply(M.transport G X F(r 3)Zero(xt(r 1)(r 3)));[apply symmetry;exact cut|apply symmetry;exact context|exact(M.initial _ _ _ _ _ _ _ _ ready)].
 - exact hit.
 - intros J f z E a v move old ed before;rewrite M.eval in before|-*.
   pose proof(move _ ready)as rr;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rr.
   pose(link:=and_right _ _ _ ed). pose(op:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ old)))))).
   pose(b:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[z 2;z 3;z 4;z 6]0 op)).
   eapply(M.transport J(rename_parameters f X)(O.rename_parameters f F)(rn f(r 3))(Succ(z 2))(xt(z 1)a));[apply symmetry;field link|apply symmetry;field link|].
   exact(M.step _ _ _ _ _ _ _ _ _ _ rr(transitive _ _ _ _ b(move _ cover))before).
Qed.
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Definition lookup_on_path G Q X F T A v r p q root s D C B
 (base:H.basis G Q F T A(wide v)v r p q root s D C)(ready:derives G(cfg X F T A(wide v)r))
 (cover:derives G(Le(syntax_bound Q)(syntax_bound X)))(size:derives G(Le(it 177 v)(syntax_bound X)))
 (use:forall J f Y,mv G J f->derives J(get(rename_parameters f X)(rn f(s 1))(rn f(s 2))Y)->
 derives J(off(O.rename_parameters f F)Zero(Succ(rn f(s 2)))(rn f(r 3))Y)->derives J(rename_formula f B)):derives G B.
Proof.
 pose(rq:=H.ready base). pose(mf:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rq)))).
 pose(state:=and_left _ _ _ (H.physical base)). pose(hit:=and_left _ _ _ (and_right _ _ _ (H.physical base))).
 pose(ty:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ state)))).
 pose(inside:=ArithmeticFusedSymbolicFreshLookup.source_model _ _ _ _ _ _ _ rq).
 pose(context:=ArithmeticTypingOffsetCarrier.typed_context G F(Succ(s 0))(s 1)(s 4)(s 5)mf(ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ inside ty)).
 pose(bd:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing)[Succ(s 0);s 1;s 4;s 5]i ty)).
 pose(limit:=and_right _ _ _ (H.small base)).
 pose(age:=ArithmeticFusedSymbolicVariableDepth.full _ _ _ _ _ _ _ _ _ (and_left _ _ _ (H.start base))hit).
 pose(ix:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ age).
 pose(cert0:=scope_lookup G v(O.scope_bound F)(O.scope_table F)(syntax_bound X)(syntax_table X)(Succ(s 0))(s 1)(s 2)
 (ArithmeticTypingOffsetModels.scope_original _ _ mf)(original_model _ _ (and_left _ _ _ ready))context(transitive _ _ _ _ (bd 0)limit)(transitive _ _ _ _ (bd 1)limit)size(ArithmeticSuccessorDeductions.successor_monotone _ _ _ ix)).
 pose(track:=track_in _ _ _ _ _ _ _ _ _ _ _ _ _ _ ready cover(H.cut0 base)(H.ctx base)hit).
 eapply ex_elim;[exact cert0|]. match goal with |-derives (?U::?K) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G U);pose(lk:=and_right _ _ _ (here K U))end.
 pose proof(m _ track)as tr;rewrite M.tracked_ren in tr. unfold shift_formula;eapply(use _ S(Var 0)m);[exact lk|exact(M.at_lookup _ _ _ _ _ _ _ tr lk)].
Qed.
Definition provide G Q F T A v r p q root s D C B
 (base:H.basis G Q F T A(wide v)v r p q root s D C)
 (use:forall J f X Y,mv G J f->derives J(conditions X)->derives J(Le(syntax_bound X)(it 433(rn f v)))->
 derives J(get X(rn f(s 1))(rn f(s 2))Y)->derives J(off(O.rename_parameters f F)Zero(Succ(rn f(s 2)))(rn f(r 3))Y)->derives J(rename_formula f B)):derives G B.
Proof.
 eapply(ArithmeticSourceModelWitnesses.with_model G(it 177 v));intros J f R N S0 U m _ _ _ _ mx;rewrite iterate_rename in mx.
 pose(X:=inst(it 177(rn f v))R N S0 U). pose(b:=H.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m base);rewrite ArithmeticFusedPathDeclarationAllocation.wide_ren in b.
 pose(ready:=H.ready b). pose(size:=ArithmeticSourceModelWitnesses.carriers J(it 177(rn f v))(it 177(rn f v))(reflexive _ _)).
 rewrite <-iterate_add in size. assert(sx:derives J(Le(syntax_bound X)(it 433(rn f v))))by exact(and_left _ _ _ size).
 pose(growth:=height_monotone 433 2471 ltac:(lia) J(rn f v)).
 assert(cfg0:derives J(cfg X(O.rename_parameters f F)(rn f T)(rn f A)(wide(rn f v))(fun i=>rn f(r i)))).
 {apply and_intro;[exact mx|apply and_intro;[field ready|apply and_intro;[field ready|apply and_intro;[exact(transitive _ _ _ _ sx growth)|apply and_intro;[exact(transitive _ _ _ _ (and_right _ _ _ size)growth)|field ready]]]]]. }
 pose(price:=ArithmeticTypedModelSyntax.syntax_cover J(it 177(rn f v))).
 pose(cov:=transitive _ _ _ _ (and_left _ _ _ (H.small b))(transitive _ _ _ _ (increasing 177 _ _)price)).
 eapply(lookup_on_path _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ b cfg0 cov price).
 intros K g Y move lk offset0;rewrite ArithmeticDomainSyntax.rename_formula_comp. set(fg:=fun i=>g(f i)).
 eapply(use K fg(rename_parameters g X)Y(ArithmeticSourceStageSelection.compose _ _ _ _ _ m move)).
 - pose proof(move (conditions X)mx)as mk;rewrite conditions_rename in mk;exact mk.
 - pose proof(move _ sx)as sk;cbn[rename_formula]in sk;rewrite iterate_rename,rename_term_comp in sk;exact sk.
 - unfold fg;rewrite <-(rename_term_comp (s 1)g f),<-(rename_term_comp (s 2)g f);exact lk.
 - unfold fg;rewrite <-(rename_term_comp (s 2)g f),<-(rename_term_comp (r 3)g f).
   assert(act:O.rename_parameters g(O.rename_parameters f F)=O.rename_parameters (fun i=>g(f i)) F).
   {unfold O.rename_parameters;rewrite O.map_parameters_compose;apply O.map_parameters_ext;intro t;apply rename_term_comp. }
   rewrite <-act;exact offset0.
Qed.
End ArithmeticFusedPathDeclarationLookupProvider.
Print Assumptions ArithmeticFusedPathDeclarationLookupProvider.provide.
