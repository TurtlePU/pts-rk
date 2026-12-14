From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixOrdinaryJobHost RadixOrdinaryPiSteps RadixOrdinaryGuardHost.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryPiRun RadixOrdinaryDecideNative RadixOrdinaryGuardOps.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Lemma select {U:Set} f rs a b p x y synth t z(o:term label U):let src:=RadixOrdinaryExprRun.Two a b in let dst:=RadixOrdinaryExprRun.One p in
 RadixOrdinaryGuardOps.well f rs src x->RadixOrdinaryGuardOps.well f rs dst y->
 exists d,RadixBackendWire.path pos table(chosen(RadixOrdinaryStageRun.Product a b)dst synth t z o)d d(RadixOrdinaryPiRun.input(RadixOrdinaryExprRun.identity a)(RadixOrdinaryExprRun.identity b)(RadixOrdinaryExprRun.start p)synth t z o) /\ d<=8*f+12.
Proof. intros src dst [A[Fa[Ia[Pa Na]]]][B[Fb[Ib[Pb Nb]]]];
 set(ln:=RadixOrdinaryExprRun.size_word src);set(rn:=RadixOrdinaryExprRun.size_word dst);
 set(garbage:=[@RadixOrdinaryDecideNative.packet unit(RadixOrdinaryExprRun.material src);RadixOrdinaryDecideNative.word ln;RadixOrdinaryDecideNative.idterm dst;RadixOrdinaryDecideNative.word rn]);
 set(lhs:=@RadixOrdinaryDecide.c unit RadixOrdinaryDecide.PiTask[RadixOrdinaryDecideNative.idterm src;RadixOrdinaryDecideNative.packet(RadixOrdinaryExprRun.material dst);RadixOrdinaryDecideNative.store synth;RadixOrdinaryDecideNative.store t;RadixOrdinaryDecideNative.store z;var tt]);
 set(rhs:=@RadixOrdinaryDecide.c unit RadixOrdinaryDecide.CheckPi []);
 assert(Forall(RadixOrdinaryDecideNative.light f)garbage)as All by(unfold garbage;constructor;[apply RadixOrdinaryDecideNative.packet_clean,Fa|constructor;[apply RadixOrdinaryDecideNative.light_word;unfold ln;exact(eq_ind_r (fun n=>n<=f)(Nat.le_refl f)Pa)|constructor;[apply RadixOrdinaryDecideNative.id_clean,Ib|constructor;[apply RadixOrdinaryDecideNative.light_word;unfold rn;exact(eq_ind_r (fun n=>n<=f)(Nat.le_refl f)Pb)|constructor]]]]);
 destruct(@RadixOrdinaryDecideNative.empty_clear unit f garbage All lhs rhs)as[d[P Bound]];
 pose proof(@dec_path U _ _ _ _ o P)as Run;
 assert(E:from_decide(equation lhs rhs)o=RadixOrdinaryPiRun.input(RadixOrdinaryExprRun.identity a)(RadixOrdinaryExprRun.identity b)(RadixOrdinaryExprRun.start p)synth t z o).
 { unfold lhs,rhs;change(RadixOrdinaryExprRun.material dst)with(RadixOrdinaryMaterialRun.At(RadixOrdinaryExprRun.start p));rewrite RadixOrdinaryDecideNative.pack_at;unfold from_decide,graft,RadixOrdinaryDecide.c;cbn [place rename sub_graph sub_term map];rewrite !dec_store,dec_word;
   change(sub_term(fun _:unit=>o)(rename K(RadixOrdinaryDecideNative.idterm src)))with(node(agent Pair)[sub_term(fun _:unit=>o)(rename K(RadixOrdinaryDecideNative.word(RadixOrdinaryExprRun.identity a)));sub_term(fun _:unit=>o)(rename K(RadixOrdinaryDecideNative.word(RadixOrdinaryExprRun.identity b)))]);now rewrite !dec_word. }
 rewrite E in Run;exists d;split;[exact Run|cbn[length garbage]in Bound;lia]. Qed.
Print Assumptions select.
