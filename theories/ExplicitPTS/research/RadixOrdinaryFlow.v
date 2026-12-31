From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector PRAMNames Intervals CompactRecords CompactScope RAMPortGraph RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft.
From PTSrk.ExplicitPTS.research Require Import RadixOrdinaryHost RadixOrdinarySteps RadixOrdinaryCompile RadixOperandForest.
From PTSrk.ExplicitPTS.research Require RadixOrdinaryForest RadixOrdinaryPorts RadixOrdinaryBudget RadixArgumentLayout RadixArgumentFlow RadixArgumentWidths RadixOperandCopy.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Definition input {U:Set} w mode pt(marks bank o:term label U):=equation(a(RadixPoolHost.ready mode)[rename syntax pt;marks;bank])(cc Launch[bytes(digits w 0);o]).
Definition output {U:Set} w mode x lib(marks bank o:term label U):=let rs:=RadixOrdinaryBudget.roots lib x in let n:=RadixOrdinaryForest.count x in
 equation(data w(RadixArgumentLayout.text rs))(a(RadixArgumentHost.New RadixArgumentHost.Finish)[dir w(rev(RadixArgumentLayout.directory rs 0));bytes(digits w n);bytes(digits w(RadixArgumentLayout.total rs));cc Saved[bytes(digits w n);cc(Hold mode)[src x;marks;bank;o]]]).
Lemma singleton {U:Set} w b e:@pile U w b [e]=shape RadixArgumentMachine.Cons[expr w b e;shape RadixArgumentMachine.Nil[]].
Proof. unfold pile,RadixArgumentFlow.stack;cbn[RadixArgumentMachine.pile RadixArgumentMachine.push RadixArgumentMachine.c rename map];unfold expr;now rewrite rename_twice. Qed.
Ltac fire:=apply RadixBackendWire.one,RadixBackendWire.firing;reflexivity.
Ltac step1:=eapply RadixBackendWire.link;[fire|].
Theorem words {U:Set} w b mode x lib(marks bank o:term label U):logical x=library_node lib->T.width_ok b(@drawing U x)->RadixArgumentLayout.legal_file lib->b<=w->2*RadixOrdinaryForest.count x<=2^w->
 exists d,RadixBackendWire.path pos table(input w mode(drawing x)marks bank o)d d(output w mode x lib marks bank o) /\ d<=4*agents(@drawing U x)+(23*w+2*b+80)*RadixOrdinaryForest.count x+7*w+30.
Proof. intros Eq Wide Scoped SW Cap;set(n:=RadixOrdinaryForest.count x);set(rs:=RadixOrdinaryBudget.roots lib x);set(es:=RadixArgumentRead.all_events b rs []).
 assert(Uni:RadixOperandTokenSafe.uniform b x)by(eapply RadixOperandTokenSafe.shape_width;[exact Wide|lia]).
 assert(Space:S(RadixArgumentLayout.total rs)<=2*n)by(apply RadixOrdinaryBudget.capacity,Eq).
 assert(Valid:Forall(RadixArgumentWidths.valid b)rs)by(unfold rs,RadixOrdinaryBudget.roots;apply RadixArgumentWidths.all_fit;[eapply RadixArgumentWidths.bounds_file;[exact Eq|exact Wide|exact Scoped]|constructor;[apply RadixOrdinaryForest.width,Uni|constructor]]).
 set(z:=@bytes U(digits w 0));set(nn:=@bytes U(digits w n));set(hold:=cc(Hold mode)[src x;marks;bank;o]);set(park:=cc Saved[nn;hold]);
 set(comp:=a(RadixArgumentHost.New RadixArgumentHost.Compiled)[z;z;nn;a(RadixArgumentHost.Core(RadixArgumentHost.H.Eval RadixOperandTokenMachine.Nil))[];park]);
 set(survey:=a(RadixArgumentHost.New RadixArgumentHost.Surveyed)[z;nn;a(RadixArgumentHost.Core(RadixArgumentHost.H.Eval RadixOperandTokenMachine.Nil))[];park]);
 set(finish:=a(RadixArgumentHost.New RadixArgumentHost.Finish)[dir w(rev(RadixArgumentLayout.directory rs 0));nn;bytes(digits w(RadixArgumentLayout.total rs));park]);
 destruct(@RadixOrdinaryCompile.file U w b x lib [RadixOrdinaryForest.project x 0] comp Eq Wide Scoped)as[dc[Compile Cc]];fold rs in Compile;unfold begin_file in Compile;rewrite singleton in Compile.
 pose proof(@scan U w b rs survey ltac:(unfold n in *;lia))as Survey;pose proof(@eval U w b rs finish SW Valid)as Eval;cbn zeta in Eval;fold es in Eval.
 exists(1+(RadixOperandCopy.fee x+(1+(RadixOperandCopy.fee x+(1+((2*w+1)+(1+(RadixOperandOwner.fee w x+(1+(RadixOrdinaryPorts.cost x+(1+((2*w+1)+(1+(RadixOperandOwner.fee w x+(1+((2*w+1)+(1+(dc+(1+(1+(RadixArgumentRead.total_cost w rs+(1+RadixOperandTokenMachine.cost w es))))))))))))))))))))));split.
 - set(t:=@src U x);set(tree:=@owned U w 0 x);set(e:=@expr U w b(RadixOrdinaryForest.project x 0)).
   assert(Bnd:n<=2^w)by(unfold n in *;lia).
   pose proof(@copy U x(cc(Fork0 mode)[marks;bank;z;o]))as P1.
   pose proof(@copy U x(cc Fork1[z;hold]))as P2.
   pose proof(@split_zero U w(cc Numbers[t;t;hold]))as P3.
   pose proof(@number U w x(cc Count1[t;z;hold])Bnd)as P4.
   pose proof(@project U w b x(cc Projected[t;nn;z;hold])Wide)as P5.
   pose proof(@split_zero U w(cc Again[e;t;nn;hold]))as P6.
   pose proof(@number U w x(cc Count2[e;nn;z;hold])Bnd)as P7.
   pose proof(@split_zero U w(cc Prepare[e;tree;nn;nn;hold]))as P8.
   Ltac connect trace:=lazymatch type of trace with RadixBackendWire.path _ _ ?start _ _ _=>
     eapply RadixBackendWire.link with(h:=start);[fire|];eapply RadixBackendWire.link;[exact trace|]end.
   connect P1. connect P2. connect P3. connect P4. connect P5. connect P6. connect P7. connect P8. connect Compile.
   step1;connect Survey. eapply RadixBackendWire.link;[fire|exact Eval].
 - pose proof(@RadixOperandCopy.budget U x);pose proof(RadixOperandOwner.cost w x);pose proof(@RadixOrdinaryPorts.budget b x Uni);pose proof(RadixArgumentRead.cost w rs);
 pose proof(@RadixOrdinaryBudget.total_work lib x Eq);pose proof(RadixOperandTokenMachine.work w es);assert(Le:length es=RadixArgumentLayout.total rs)by(unfold es;rewrite RadixArgumentRead.text_count;cbn[length];lia).
 unfold RadixArgumentMachine.budget in Cc;change(RadixOperandOwner.Bounds.nodes x)with n in *;unfold es,rs,n in *;nia. Qed.
Print Assumptions words.
