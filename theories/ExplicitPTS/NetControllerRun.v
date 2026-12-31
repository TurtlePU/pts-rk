From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetAdd NetControl NetCircuit NetCost NetBounds NetStore NetInput NetPrecision NetFraming NetScheduleBound NetFiniteRun.
From PTSrk.ExplicitPTS Require PRAMController PRAMControllerRun PRAMKernels.

(** The physical input is a file of banks. The named controller's proof
    supplies exclusivity for every one of its writes. The height, ports
    and intermediate word bounds are derived here. *)
Definition height_needed cs:=Nat.log2_up(max_width cs).
Definition source_bits {h} (f:file h) ports:=h+file_width f ports+1.
Theorem comparison_controller mode n q arena cap fresh steps:
 let ks:=PRAMController.schedule mode n q arena cap fresh steps in
 let cs:=PRAMController.execute mode n q arena cap fresh steps in
 let h:=height_needed cs in let ports:=used_ports 333 cs in forall input:file h,
 let b:=source_bits input ports in let w:=precision b cs in
 let z:=PRAMKernels.semantics ks(represented ports input) in
 exists bs d v,NetCircuit.runs(Begin(complete_code ports w cs 333)(packed ports input))d v(stream bs) /\
 (number bs=0 \/ number bs=1) /\ (number bs=1 <-> (forall i,i<q->z 279 i<>0) /\(forall i,i<n->z 277 i<>0)) /\
 d<=code_bound ports h cs*overhead h (allocated ports h w) /\
 v<=code_bound ports h cs*overhead h (allocated ports h w)*2^h.
Proof. intros ks cs h ports input b w z;set(m:=represented ports input).
 destruct(PRAMControllerRun.controller_answer mode n q arena cap fresh steps m)as [L [Bit Answer]];fold ks cs in L,Bit,Answer;fold z in Answer.
 assert(H:h<b)by(unfold b,source_bits;lia). assert(Cap:max_width cs<=2^h)by(apply binary_capacity).
 assert(Small:narrow ports b input).
 { intros p P;destruct(physically_bounded _ input ports p P)as [R F];unfold b,source_bits;split;[intros i I;specialize(R i I);lia|lia]. }
 destruct(finite_program 333 cs h input b H Cap Small L) as [bs [d [v [Go [V [D T]]]]]].
 exists bs,d,v;split;[exact Go|rewrite V;fold ports m;split;[exact Bit|split;[exact Answer|split;assumption]]]. Qed.
