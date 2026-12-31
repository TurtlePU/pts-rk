From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetControl NetCircuit PRAMProgram PRAMSourceTape PRAMPatternRules PRAMPatternSelection PRAMCodePattern PRAMCircuitRules PRAMCircuitLocal.
Import ListNotations.
Definition code_id o:=match o with identity=>0|copy=>1|drop=>2|first=>3|second=>4|broadcast=>5|literal=>6
 |map_lanes Normalize=>7|map_lanes Halve=>8|map_lanes SelectValue=>9|map_lanes BlankZero=>10|map_lanes(Arithmetic op)=>11+arithmetic_tag op
 |zip=>17|fetch=>18|write=>19|lanes=>20|join_banks=>21|split_bank=>22|count=>23|first_input=>24|sequence=>25|parallel=>26 end.
Definition arg_fields o:=match o with sequence|parallel=>[Wire 0;Wire 1]|literal|broadcast=>[Wire 0]|_=>[]end.
Definition pattern o:patch:=(match o with sequence=>Cell(Wire 0)(Wire 1)|parallel=>Fork(Wire 0)(Wire 1)
 |o=>atom(code_id o)(arg_fields o)end,packed(code_id o)(arg_fields o)).
Definition stock:=map pattern codes.
Definition arguments p:=match p with Seq a b|Par a b=>[encode a;encode b]
 |Op(Literal xs)|Op(BroadcastWord xs)=>[stream xs]|_=>[]end.
Definition carried w:=match w with data x=>x|program p=>encode p|_=>Nil end.
Lemma wires_carried p:arguments p=map carried(code_args p).
Proof. destruct p as [g| | ];[destruct g| | ];reflexivity. Qed.
Lemma complete o:In o codes.
Proof. destruct o;try match goal with f:local_map|-_=>destruct f end;try match goal with a:arithmetic|-_=>destruct a end;
 cbn [codes In];repeat first[left;reflexivity|right]. Qed.
Lemma installed o:linear(pattern o).
Proof. destruct o;try match goal with f:local_map|-_=>destruct f end;try match goal with op:arithmetic|-_=>destruct op end;vm_compute.
 all:split;[apply Permutation_refl|repeat constructor;cbn;intuition congruence]. Qed.
Theorem finite_linear:Forall linear stock /\ orthogonal stock=true.
Proof. split;[apply Forall_forall;intros r I;apply in_map_iff in I as [o[<- _]];apply installed|vm_compute;reflexivity]. Qed.
Theorem entry p:let o:=symbol p in let args:=arguments p in
 In(pattern o)stock /\ realizes(pattern o)(encode p)(packed(code_id o)args) /\ choose(pattern o)(encode p)=Some(packed(code_id o)args).
Proof. intros o args;assert(R:realizes(pattern o)(encode p)(packed(code_id o)args)).
 { unfold o,args;destruct p as [g|p q|p q];[destruct g| | ];try match goal with f:local_map|-_=>destruct f end;
   try match goal with op:arithmetic|-_=>destruct op end;unfold realizes;match goal with |-exists _, _ /\ _ = packed _ ?args=>exists args end;split;reflexivity. }
 split;[apply in_map,complete|split;[exact R|apply choose_exact;auto using installed]]. Qed.
Lemma observation_budget:forall o,agents(fst(pattern o))+List.length(wires(fst(pattern o)))<=30.
Proof. intros o;destruct o;try match goal with f:local_map|-_=>destruct f end;try match goal with op:arithmetic|-_=>destruct op end;vm_compute;lia. Qed.
