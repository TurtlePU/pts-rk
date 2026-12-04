(** Lookup in the caller's receiving raw model after deleting a declaration.
    [bump k j i] covers both regions on either side of the deleted index. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedLookup Require SurvivorData SurvivorWalk SurvivorBank.
From ManuscriptFundedDepth Require Depth.
From ManuscriptCutScope Require Tip Banks.
From ManuscriptCutTip Require Scoped.
From ManuscriptFormationGraph Require CutFrames CutBranches CutAppBase.
From ManuscriptPassTelescope Require Survivors.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticFusedContextRecovery ArithmeticTermTowerBounds
 ArithmeticNaturalFunctionality ArithmeticDomainSyntax ArithmeticIndexBump.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation raw B R:=(model B R(Succ B)).
Local Abbreviation old e:=(fact(e 2)(Succ(e 1))). Local Abbreviation recv e:=(fact(e 6)(Succ(e 5))).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation bump:=ArithmeticIndexBump.bump.
Definition context_cost m D:=ArithmeticFusedContextRecovery.capacity(invoke Context[m;D]).
Lemma context_room G m D b (dm:derives G(Le m b))(dt:derives G(Le D b)):derives G(Le(context_cost m D)(it 384 b)).
Proof.
 pose(F:=fun i:nat=>match i with 0=>m|_=>D end).
 pose proof(ArithmeticTermTowerBounds.expression_bound (context_cost(Var 0)(Var 1)) G F b ltac:(intros [|i];assumption))as h.
 unfold context_cost in h;rewrite ArithmeticFusedContextRecovery.capacity_subst,ArithmeticCallSyntax.invoke_subst in h.
 eapply transitive;[exact h|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Definition four G a b c d Z (use:forall J f,mv G J f->forall M U V X,
 derives J(raw(rn f a)M)->derives J(raw(rn f b)U)->derives J(raw(rn f c)V)->derives J(raw(rn f d)X)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Banks.two G a b);intros J f mf M U hm hu.
 eapply(Banks.two J(rn f c)(rn f d));intros K g mg V X hv hx.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(use K _ (Banks.compose _ _ _ _ _ mf mg)(rn g M)(rn g U)V X).
 - pose proof(mg _ hm)as p;rewrite model_rename in p;cbn [rename_term]in p;rewrite ArithmeticEquality.rename_term_comp in p;exact p.
 - pose proof(mg _ hu)as p;rewrite model_rename in p;cbn [rename_term]in p;rewrite ArithmeticEquality.rename_term_comp in p;exact p.
 - rewrite <-ArithmeticEquality.rename_term_comp;exact hv.
 - rewrite <-ArithmeticEquality.rename_term_comp;exact hx.
Qed.
Theorem from_bank G e w T seed n0 i j t Y M U V X
 (src:derives G(raw(e 1)(e 2)))(dst:derives G(raw(e 5)(e 6)))
 (floor:derives G(Le(it 1024(e 1))(e 7)))(ceiling:derives G(Le(it 1024(e 7))(e 5)))
 (sm:derives G(raw(Scoped.width(e 1))M))(sub:derives G(raw(it 256(e 7))U))
 (mid:derives G(raw(it 384(e 7))V))(shift:derives G(raw(it 512(e 7))X))
 (geo:derives G(CutFrames.geometry e))(op:derives G(old e Scope[n0;e 16]))(cap:derives G(Le(w 5)(e 1)))
 (trace:derives G(CutFrames.traces true e w T seed))
 (oc:derives G(old e Context[Succ(Add n0(w 5));w 1]))(dc:derives G(recv e Context[Add n0(w 5);w 3]))
 (looked:derives G(old e Lookup[w 1;i;t]))(cut:derives G(recv e Substitute[w 5;w 4;t;Y]))
 (index:derives G(bump(w 5)j i)):derives G(recv e Lookup[w 3;j;Y]).
Proof.
 pose(p:=SurvivorBank.params(e 1)(e 2)(e 7)(e 5)(e 6)n0 M U V X).
 pose(bank:=SurvivorBank.pack G e n0 M U V X src dst floor ceiling sm sub mid shift).
 pose(walk:=SurvivorWalk.run G e p w T seed bank geo op cap trace).
 pose(tip:=CutAppBase.tip _ true _ _ _ _ _ (and_left _ _ _ geo)(and_right _ _ _ trace)).
 pose(dom:=CutAppBase.field G e w 3 ltac:(lia)tip).
 pose(sb:=Workspace.field _ _ _ _ _ 0 oc).
 pose(mb:=transitive _ _ _ _ (successor_right G _ _ (reflexive G(Add n0(w 5))))sb).
 pose(wb:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 1024 G(e 1))floor).
 pose(room:=context_room _ _ _ _ (transitive _ _ _ _ mb wb)dom).
 pose(c:=ArithmeticFusedContextRecovery.recover G _ _ _ _ _ _ _ dst mid room dc(reflexive _ _)).
 exact(Survivors.use G p _ _ _ _ i j t Y(SurvivorBank.unpack G e p bank)
   (imp_elim _ _ _(imp_elim _ _ _(and_right _ _ _ walk)oc)c)index looked cut).
Qed.
Theorem at_tip G e w T seed n0 n m i j t Y
 (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))
 (floor:derives G(Le(it 1024(e 1))(e 7)))(ceiling:derives G(Le(it 1024(e 7))(e 5)))
 (root:derives G(old e Natural[e 12;n0]))(root_succ:derives G(old e Natural[e 15;Succ n0]))
 (op:derives G(old e Scope[n0;e 16]))(at_depth:derives G(old e Natural[w 0;n]))(ctx:derives G(old e Context[n;w 1]))
 (dst_num:derives G(recv e Natural[w 2;m]))(dst_ctx:derives G(recv e Context[m;w 3]))
 (trace:derives G(CutFrames.traces true e w T seed))(looked:derives G(old e Lookup[w 1;i;t]))
 (cut:derives G(recv e Substitute[w 5;w 4;t;Y]))(index:derives G(bump(w 5)j i)):derives G(recv e Lookup[w 3;j;Y]).
Proof.
 pose(depth:=Depth.from_frame G true e w T seed n0 n setup geo trace root root_succ at_depth).
 pose(src:=and_left _ _ _(and_right _ _ _ setup));pose(dst:=and_left _ _ _(and_left _ _ _ setup)).
 pose(oc:=two_equal _ _ _ _ _ _ _ _(Depth.alignment depth)(eq_reflexivity _ _)ctx).
 pose(same:=ArithmeticNaturalFunctionality.natural_unique G _ _ _ _ _ dst dst_num(Depth.current depth)).
 pose(dc:=two_equal _ _ _ _ _ _ _ _ same(eq_reflexivity _ _)dst_ctx).
 eapply(four G(Scoped.width(e 1))(it 256(e 7))(it 384(e 7))(it 512(e 7)));intros J f mv M U V X sm sub mid shift.
 rewrite Scoped.width_ren in sm;rewrite ArithmeticTermTowerBounds.iterate_rename in sub,mid,shift.
 pose proof(mv _ geo)as gm;rewrite Tip.geometry_ren in gm.
 pose proof(mv _ trace)as tr;rewrite Tip.trace_ren in tr.
 pose proof(mv _ src)as orig;pose proof(mv _ dst)as dest;rewrite model_rename in orig,dest.
 pose proof(mv _ floor)as lo;pose proof(mv _ ceiling)as hi;cbn [rename_formula]in lo,hi;rewrite ArithmeticTermTowerBounds.iterate_rename in lo,hi.
 pose proof(mv _ op)as arg;pose proof(mv _ oc)as oldctx;pose proof(mv _ dc)as newctx.
 pose proof(mv _ looked)as lk;pose proof(mv _ cut)as su;rewrite fact_rename in arg,oldctx,newctx,lk,su|-*.
 exact(from_bank J(mapped(rn f)e)(mapped(rn f)w)(rn f T)(rn f seed)(rn f n0)(rn f i)(rn f j)(rn f t)(rn f Y)
   M U V X orig dest lo hi sm sub mid shift gm arg(mv _ (Depth.crossings depth))tr oldctx newctx lk su(mv _ index)).
Qed.
Print Assumptions at_tip.
