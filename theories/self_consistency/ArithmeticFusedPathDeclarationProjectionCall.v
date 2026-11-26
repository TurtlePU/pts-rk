(** A previously neutral application calling the actual projected
    variable has the full classifier of its argument. The projection is
    recognized in the original high operand and transported through
    both intervening declaration offsets. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer
 ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationSelectedSpine ArithmeticFusedPathDeclarationAllocation ArithmeticFusedPathDeclarationProjectionTransport
 ArithmeticFusedPathDeclarationProjectionIdentity ArithmeticFusedPathDeclarationProjectionReturn ArithmeticFusedPathDeclarationSourcePrefix ArithmeticFusedPathDeclarationSourceGrade
 ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicSiteGraph ArithmeticProjectedBinderBudget
 ArithmeticNumericConstructors ArithmeticNormalizedProgram ArithmeticTermTowerBounds ArithmeticTypingOffsetSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticTypedOffsetPrefix
 ArithmeticSelectedDeclarationTransport ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticOriginalApplicationOccurrences ArithmeticRankStampNodes
 ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticSourceModelWitnesses.
Module ArithmeticFusedPathDeclarationProjectionCall.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters. Module H:=ArithmeticFusedPathDeclarationHead.ArithmeticFusedPathDeclarationHead.
Module Pr:=ArithmeticFusedPathDeclarationProjectionTransport.ArithmeticFusedPathDeclarationProjectionTransport.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation var:=(unary TVar). Local Abbreviation srt:=(unary TSort).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation src:=ArithmeticSelectedDeclarationTransport.source. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation pt:=ArithmeticFusedSymbolicOffsetEvidence.point. Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state.
Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Ltac take m h law:=let r:=fresh in pose proof(m _ h)as r;rewrite law in r;exact r.
Local Opaque iterate.
Definition root_identity G Q F T A v r L (h:derives G(cfg Q F T A v r))(value:derives G(Eq(r 2)(lam L(var Zero)))):Pr.projects G(src F)(r 3).
Proof.
 pose(alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ h))). pose(mf:=and_left _ _ _ alloc).
 pose(base:=and_left _ _ _ (and_right _ _ _ alloc)). pose(old:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ h))))).
 pose(term:=and_left _ _ _ old). pose(m:=and_left _ _ _ (ArithmeticFusedPathDeclarationSourcePrefix.includes _ _ mf)).
 assert(credit:derives G(Le(invoke Natural[Zero;Zero])(O.src_bound F))).
 {eapply transitive;[|exact base]. eapply transitive;[exact(expression_bound (invoke Natural[Zero;Zero]) G(fun _=>Zero)v ltac:(intros;apply zero))|].
  apply(height_monotone _ 390);vm_compute;lia. }
 exact(ArithmeticFusedPathDeclarationProjectionIdentity.at_value G(src F)(r 0)(r 1)(r 2)(r 3)L Zero m
 (ArithmeticNumericConstructors.zero _ _ _ (and_left _ _ _ m)credit)(and_right _ _ _ term)(and_left _ _ _ term)value).
Qed.
Theorem selected G Q F T A v r p q root s D C V0 P R W B d N E f x U o c L (X:=Settings(dst F T A)P R W B)
 (base:H.basis G Q F T A(wide v)v r p q root s D C)(hit:derives G(pt Q F r(s 0)(s 2)(s 1)D(s 3)V0))(identity:derives G(Eq(r 2)(lam L(var Zero))))
 (mx:derives G(ready X))(ctx:derives G(pre(prefixes X)(Succ(s 0))(s 1)d E))(depth:derives G(Eq(Add(Succ(s 0))d)N))
 (origin:derives G(orig X N E f x U o))(head:derives G(Eq f(var c)))(chosen:derives G(num(obs X)c(Add(s 2)d))):derives G(Eq(o 0)U).
Proof.
 pose(h:=H.ready base). pose(mf:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ h)))).
 pose(old:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ h))))). pose(formed:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ old))).
 pose(st:=and_left _ _ _ (H.physical base)). pose(op:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ st)))))).
 pose(room:=ArithmeticFusedPathDeclarationSourceGrade.amount _ _ _ _ _ _ _ _ h(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[s 2;s 3;s 4;s 6]0 op))).
 pose(first:=root_identity _ _ _ _ _ _ _ _ h identity).
 pose(ready0:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ mx))). pose(mp:=and_left _ _ _ ready0). pose(i0:=and_left _ _ _ (and_right _ _ _ ready0)).
 pose(fn:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ origin)))).
 pose(limit:=transitive _ _ _ _ (right_equality _ _ _ _ depth(ArithmeticDigitBounds.extend_left _ _ _))(transitive _ _ _ _ (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 fn)(and_right _ _ _ (and_right _ _ _ ready0)))).
 eapply(ArithmeticFusedPathDeclarationSelectedSpine.through _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ base hit mx ctx depth origin head chosen).
 intros J z Y m _ tyY first0 second local. pose(P0:=O.rename_parameters z F). pose(Y0:=ren z X). pose(G0:=prefixes Y0).
 pose proof(m _ formed)as actual;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in actual.
 pose proof(m _ mf)as mf0;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mf0.
 pose proof(m _ mp)as mp0;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mp0.
 pose proof(m _ i0)as inc;rewrite ArithmeticTypedSourceTransfer.includes_rename in inc.
 pose(previous:=Pr.through J P0(rn z(r 0))(rn z(r 1))(Succ(rn z(s 2)))(rn z(r 3))(srt(rn z(r 7)))Y mf0(m _ room)actual(Pr.later _ _ _ _ _ m first)first0).
 assert(inside:Pr.projects J(src G0)Y)by(eapply(Pr.transfer J(obs Y0)(src G0)Y inc);exact previous).
 pose(current:=Pr.through J G0(Succ(rn z(s 0)))(rn z(s 1))(rn z d)Y(srt(rn z(r 7)))(pi(rn z(o 0))(rn z(o 1)))mp0(m _ limit)
 (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ inc tyY)inside local).
 pose(shift:=Pr.now _ _ _ _ _ current(eq_reflexivity _ _)).
 eapply(ArithmeticFusedPathDeclarationProjectionReturn.classified J Y0(rn z N)(rn z E)(rn z f)(rn z x)(rn z U)(fun i=>rn z(o i))(O.out_bound G0)(O.out_original G0));
 [take m mx ArithmeticSelectedStampLeaves.ready_ren|take m origin ArithmeticOriginalApplicationOccurrences.origin_ren|exact(ArithmeticTypingOffsetModels.target_original _ _ mp0)|exact shift].
Qed.
End ArithmeticFusedPathDeclarationProjectionCall.
Print Assumptions ArithmeticFusedPathDeclarationProjectionCall.selected.
