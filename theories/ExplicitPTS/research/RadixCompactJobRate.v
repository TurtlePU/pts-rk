From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryJobAccess RadixOrdinaryFileRows RadixOrdinaryJob.
Import ListNotations.
Set Implicit Arguments.
Lemma raw_cost {X:Set} w(get:X->tree) j d:RadixOrdinaryJobAccess.rate w get j d<=(100*100)*S(size(RadixOrdinaryJobAccess.target_of get d))*(w+1).
Proof. unfold RadixOrdinaryJobAccess.rate;destruct(RadixOrdinaryJobAccess.is_quick get j d);nia. Qed.
Lemma shared_cost {X:Set} w(get:X->tree) j d:RadixOrdinaryJobAccess.arg_kind j<>RadixOrdinaryJob.Applied->
 closed 0(get d)->RadixOrdinaryJobAccess.rate w get j(RadixOrdinaryJob.At d)=(12*100)*(w+1).
Proof. intros Non Cl;assert(H:RadixArgumentSites.flag(AdaptiveMarker.embed(get d))=true)by(exact(proj2(@RadixOrdinaryFileRows.live_closed 0 0 [] 0(get d)0)Cl)).
 destruct j;cbn [RadixOrdinaryJobAccess.arg_kind]in Non;try contradiction;unfold RadixOrdinaryJobAccess.rate;
 cbn [RadixOrdinaryJobAccess.is_quick];rewrite ?H;reflexivity. Qed.
Print Assumptions shared_cost.
