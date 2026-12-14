(** A variable child of an application retains its actual source lookup.
    Its independently read classifier may be larger than either of the
    physical source observations, and is paid from the wide observer. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceLeafPackets ArithmeticTypedSourceTransfer ArithmeticTypingContext ArithmeticTypingOffsetParameters
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetLambdaPath ArithmeticFusedSymbolicSiteGraph
 ArithmeticFusedSymbolicVariableDepth ArithmeticFusedSymbolicVariableSource ArithmeticFusedSymbolicVariableTarget ArithmeticFusedSymbolicLambdaReturn
 ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicCapturedFrontier ArithmeticCapturedBinderRows ArithmeticSubstitutionVariableCases
 ArithmeticFusedPathDeclarationLookup ArithmeticFusedPathDeclarationOperand ArithmeticFusedPathDeclarationOlderEndpoint
 ArithmeticParallelPassObservation ArithmeticTermTowerBounds ArithmeticBinaryConstructors ArithmeticFusedPathDeclarationChildLookup ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticSourceSubstitutionReadbackPrice ArithmeticVariableEndpointTyping ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticCallBounds ArithmeticPairDeductions ArithmeticDiscreteOrder ArithmeticTypedSourcePackets ArithmeticFusedSymbolicFreshLookup.
Module ArithmeticFusedPathDeclarationVariableChild.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSubstitutionVariableCases.ArithmeticSubstitutionVariableCases ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation ext:=(binary GExtend).
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation site:=ArithmeticFusedSymbolicOffsetSite.site.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation path:=ArithmeticFusedSymbolicSiteGraph.path.
Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation live:=ArithmeticFusedSymbolicCapturedFrontier.live. Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation price:=ArithmeticFusedSymbolicLambdaReturn.price. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].
Local Abbreviation needed:=ArithmeticFusedSymbolicVariableTarget.needed. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation radius:=ArithmeticFusedPathDeclarationSquarePrice.radius. Local Abbreviation bp:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation var:=(unary TVar). Local Abbreviation get Q D n T:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[D;n;T]).
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Local Opaque iterate.
Definition budget Z L:=And(Le(iterate 256 L)(syntax_bound Z))(Le(iterate 256 L)(normal_bound Z)).
Lemma budget_ren Z L f:rename_formula f(budget Z L)=budget(rename_parameters f Z)(rn f L).
Proof. unfold budget;cbn [rename_formula];rewrite iterate_rename;reflexivity. Qed.
Definition room G Z v L (paid:derives G(radius v Z))(small:derives G(Le L(iterate 1200 v))):derives G(budget Z L).
Proof.
 assert(cost:derives G(Le(iterate 256 L)(iterate 3413 v)))by(eapply transitive;[apply monotone;exact small|rewrite <-iterate_add;apply height_monotone;lia]).
 apply and_intro;eapply transitive;[exact cost|exact(and_left _ _ _ paid)|exact cost|exact(and_right _ _ _ paid)].
Qed.
Definition copy_at G Q Z L n D name i V z (mz:derives G (conditions Z))(incl:derives G (inc Q Z))(pay:derives G(budget Z L))
 (n0:derives G (Le n L))(d0:derives G (Le D L))(v0:derives G (Le V L))
 (z0:derives G (Le z L))(formed:derives G (wf Z n D))(numeric:derives G (num Q name i))
 (within:derives G (Le(Succ i)n))(target:derives G (get Z D i V))(out:derives G (Eq(var name)z)):derives G (ty Z n D z V).
Proof.
 assert (nb:derives G (Le name L)).
 { eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|eapply left_equality;[apply symmetry;exact out|exact z0]]. }
 pose (room:=ArithmeticVariableEndpointTyping.room G n D name V L n0 d0 nb v0).
 pose (nv:=ArithmeticTypedSourceTransfer.numeric G Q Z Natural _ incl numeric).
 pose (value:=ArithmeticVariableEndpointTyping.at_code G Z n D name i V _ mz formed nv target within room (and_left _ _ _ pay)(and_right _ _ _ pay)).
 eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ value)];eqs.
Qed.
Definition copy G Q Z v n D name i V z (mz:derives G (conditions Z))(incl:derives G (inc Q Z))(pay:derives G(radius v Z))
 (n0:derives G (Le n(iterate 1150 v)))(d0:derives G (Le D(iterate 1150 v)))(v0:derives G (Le V(iterate 1150 v)))
 (z0:derives G (Le z(iterate 1150 v)))(formed:derives G (wf Z n D))(numeric:derives G (num Q name i))
 (within:derives G (Le(Succ i)n))(target:derives G (get Z D i V))(out:derives G (Eq(var name)z)):derives G (ty Z n D z V).
Proof. eapply(copy_at G Q Z(iterate 1150 v)n D name i V z mz incl);[eapply room;[exact pay|apply height_monotone;lia]|exact n0|exact d0|exact v0|exact z0|exact formed|exact numeric|exact within|exact target|exact out]. Qed.
Definition physical_at G Q Z L n C k U t a T x h z D V (mq:derives G (conditions Q))(mz:derives G (conditions Z))(incl:derives G (inc Q Z))(pay:derives G(budget Z L))
 (n0:derives G (Le n L))(d0:derives G (Le D L))(v0:derives G (Le V L))
 (z0:derives G (Le z L))(cut:derives G (Le k n))(formed:derives G (wf Z n D))
 (source:derives G (ty Q (Succ n) C t T))(op:derives G (row Q n k U t x h z))(shape:derives G (Eq t(var a)))
 (solve:ArithmeticFusedSymbolicVariableTarget.obligations G Q Z n C k U a T x h z D V):derives G (ty Z n D z V).
Proof.
 eapply ArithmeticFusedSymbolicVariableSource.select;[exact mq|exact source|exact op|exact shape|];intros J f mode i b m data;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 pose (target:=solve J f mode i b m data). pose proof (m _ mz) as mm;rewrite conditions_rename in mm. pose proof (m _ incl) as ii;rewrite ArithmeticTypedSourceTransfer.includes_rename in ii.
 pose proof (m _ pay) as pp;rewrite budget_ren in pp.
 pose proof (m _ n0) as bn;pose proof (m _ d0) as bd;pose proof (m _ v0) as bv;pose proof (m _ z0) as bz;
 cbn [rename_formula] in bn,bd,bv,bz.
 pose proof (m _ formed) as ww;unfold wf in ww;rewrite ArithmeticNormalizedFacts.ArithmeticNormalizedFacts.fact_rename in ww.
 pose (P:=rename_parameters f Q). pose (W:=rename_parameters f Z).
 destruct mode.
 - eapply (copy_at J P W (rn f L)(rn f n)(rn f D)(rn f a)i (rn f V)(rn f z)mm ii pp bn bd bv bz ww);[field data|eapply (transitive J (Succ i)(rn f k)(rn f n));[field data|exact (m _ cut)]|exact target|field data].
 - eapply ArithmeticFusedSymbolicVariableTarget.selected;[exact mm|exact ii|exact target|field data].
 - eapply (copy_at J P W (rn f L)(rn f n)(rn f D)b i (rn f V)(rn f z)mm ii pp bn bd bv bz ww);[field data|apply ArithmeticDiscreteOrder.reflects;field data|exact target|field data].
Qed.
Definition physical G Q Z v n C k U t a T x h z D V (mq:derives G (conditions Q))(mz:derives G (conditions Z))(incl:derives G (inc Q Z))(pay:derives G(radius v Z))
 (n0:derives G (Le n(iterate 1150 v)))(d0:derives G (Le D(iterate 1150 v)))(v0:derives G (Le V(iterate 1150 v)))
 (z0:derives G (Le z(iterate 1150 v)))(cut:derives G (Le k n))(formed:derives G (wf Z n D))
 (source:derives G (ty Q (Succ n) C t T))(op:derives G (row Q n k U t x h z))(shape:derives G (Eq t(var a)))
 (solve:ArithmeticFusedSymbolicVariableTarget.obligations G Q Z n C k U a T x h z D V):derives G (ty Z n D z V).
Proof. eapply(physical_at G Q Z(iterate 1150 v)n C k U t a T x h z D V mq mz incl);[eapply room;[exact pay|apply height_monotone;lia]|exact n0|exact d0|exact v0|exact z0|exact cut|exact formed|exact source|exact op|exact shape|exact solve]. Qed.
Theorem variable G Q P F T A budget r p q root s D C v t a X x h z raw d V
 (ready:derives G(cfg Q F T A budget r))(mp:derives G(conditions P))(incl:derives G(inc Q(dst F T A)))
 (pd:derives G(radius v(dst F T A)))(small:derives G(bp P(iterate 1150 v)))(source:derives G(bp Q v))(fr:derives G(frame p))
 (base:derives G(site Q F r(root 0)(root 2)(root 1)(r 1)(root 3)))(zero_cut:derives G(Eq(root 2)Zero))
 (root_ctx:derives G(Eq(root 1)(ext(r 1)(r 3))))(live0:derives G(live Q(dst F T A)p q(vertex root(r 1))s D C))
 (orig:derives G(ty Q(Succ(s 0))(s 1)t X))(subject:derives G(row Q(s 0)(s 2)(s 3)t x h z))
 (classifier:derives G(row P(s 0)(s 2)(s 3)X raw d V))(shape:derives G(Eq t(var a))):derives G(ty(dst F T A)(s 0)D z V).
Proof.
 pose(state:=and_left _ _ _ live0). pose(hit:=and_left _ _ _ (and_right _ _ _ live0)).
 pose(site0:=ArithmeticFusedSymbolicOffsetLambdaPath.travel _ _ _ _ _ _ _ _ _ _ _ _ _ ready fr base hit).
 pose(depth:=ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ (and_left _ _ _ site0)).
 pose(mq:=and_left _ _ _ ready). pose(mz:=and_left _ _ _ (and_right _ _ _ ready)).
 pose(class:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ live0)))).
 pose(formed:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ mz)class).
 pose(fields:=ArithmeticFusedSymbolicTargetWindow.fields _ _ _ _ _ state).
 pose(bd:=ArithmeticFusedSymbolicTargetWindow.bound _ _ _ _ (and_left _ _ _ (and_right _ _ _ site0))(and_left _ _ _ (and_right _ _ _ fields))).
 pose(rnq:=ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 0 (and_right _ _ _ subject)).
 pose(rz:=ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3 (and_right _ _ _ subject)).
 pose(rv:=ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3 (and_right _ _ _ classifier)).
 pose(vq:=and_right _ _ _ source). pose(base_price:=increasing 1150 G v).
 assert(sizeD:derives G(Le D(iterate 1150 v)))by(eapply transitive;[exact bd|eapply transitive;[apply(monotone 128);exact vq|apply height_monotone;lia]]).
 assert(paid:derives G(Le(iterate 1150 v)(iterate 3413 v)))by(apply height_monotone;lia).
 assert(pi:derives G(inc P(dst F T A)))by(apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mp|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mz|apply and_intro;eapply transitive;[exact(and_left _ _ _ small)|eapply transitive;[exact paid|exact(and_left _ _ _ pd)]|exact(and_right _ _ _ small)|eapply transitive;[exact paid|exact(and_right _ _ _ pd)]]]]).
 pose(cls:=ArithmeticFusedSymbolicFreshLookup.row_up _ _ _ _ _ _ _ _ _ _ pi classifier).
 pose(alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready))).
 assert(room:derives G(Le(s 0)(O.amount F)))by(eapply transitive;[exact rnq|eapply transitive;[field ready|eapply transitive;[apply increasing|field alloc]]]).
 eapply(physical G Q(dst F T A)v(s 0)(s 1)(s 2)(s 3)t a X x h z D V mq mz incl pd);
 [eapply transitive;[exact rnq|eapply transitive;[exact vq|exact base_price]]|exact sizeD|exact(transitive _ _ _ _ rv(and_right _ _ _ small))|
 exact(transitive _ _ _ _ rz(transitive _ _ _ _ vq base_price))|exact depth|exact formed|exact orig|exact subject|exact shape|].
 intros J f mode i b move data.
 pose(Src:=rename_parameters f Q). pose(H:=O.rename_parameters f F). pose(node:=ren f s).
 pose proof(move _ ready)as rr;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rr.
 pose proof(move _ fr)as ff;rewrite ArithmeticParallelPassObservation.frame_rename in ff.
 pose proof(move _ base)as bb;rewrite ArithmeticFusedSymbolicOffsetSite.site_ren in bb.
 pose proof(move _ root_ctx)as ctx;cbn [rename_formula] in ctx;rewrite ArithmeticBinaryConstructors.binary_rename in ctx.
 pose proof(move _ hit)as hh;rewrite ArithmeticFusedSymbolicSiteGraph.path_ren,ArithmeticFusedSymbolicSiteGraph.vertex_ren in hh.
 pose proof(move _ formed)as ww;unfold wf in ww;rewrite ArithmeticNormalizedFacts.fact_rename in ww.
 pose proof(move _ cls)as cr;rewrite ArithmeticCapturedBinderRows.row_ren in cr.
 destruct mode.
 - exact (ArithmeticFusedPathDeclarationChildLookup.below J Src H(rn f T)(rn f A)(rn f budget)(ren f r)(ren f p)(ren f q)(ren f root)(rn f(r 1))node(rn f D)i(rn f X)(rn f raw)(rn f d)(rn f V)
 rr ff bb (move _ zero_cut)hh ww (move _ room) (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data))))(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ data)))cr).
 - exact (ArithmeticFusedPathDeclarationChildLookup.selected J Src H(rn f T)(rn f A)(rn f budget)(ren f r)(ren f p)(ren f q)(ren f root)(rn f(r 1))node(rn f D)(rn f X)(rn f raw)(rn f d)(rn f V)
 rr ff bb (move _ zero_cut)ctx hh ww (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ data)))cr).
 - exact (ArithmeticFusedPathDeclarationChildLookup.older J Src H(rn f T)(rn f A)(rn f budget)(ren f r)(ren f p)(ren f q)(ren f root)node(rn f D)i(rn f X)(rn f raw)(rn f d)(rn f V)
 rr ff bb (move _ zero_cut)ctx hh ww (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data)))))
 (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ data)))cr).
Qed.
End ArithmeticFusedPathDeclarationVariableChild.
Print Assumptions ArithmeticFusedPathDeclarationVariableChild.variable.
