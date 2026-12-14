From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixRAMTreeJobUnion RadixRAMTreeUnion RadixRAMTreeBridge RadixRAMTreeReclaim RadixRAMTreeSerial RadixRAMTreeWidth RadixOrdinaryRawHost RadixPoolMerge RadixOperandWidth.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Local Arguments RadixPoolMerge.L {_ _} _. Local Arguments RadixPoolMerge.R {_ _} _.
Definition prior s:=RadixRAMTreeJobUnion.after(RadixRAMTreeUnion.left s).
Definition data h:=prior(RadixRAMTreeSerial.dat h).
Definition gate s:=RadixRAMTreeJobUnion.after(RadixRAMTreeUnion.right s).
Definition ready:=prior(RadixRAMTreeSerial.Core(RadixRAMTreeWidth.ready true)).
Definition ctx:=prior(RadixRAMTreeSerial.Core(RadixRAMTreeWidth.Old RadixOrdinaryRawHost.Context)).
Definition view (s:RadixRAMTreeJobUnion.label):=match s with RadixPoolMerge.R(RadixPoolMerge.L(RadixRAMTreeSerial.Core x))=>RadixRAMTreeSerial.head_at x|_=>None end.
Definition isr (s:RadixRAMTreeJobUnion.label):=match s with RadixPoolMerge.R(RadixPoolMerge.L(RadixRAMTreeSerial.Core(RadixRAMTreeWidth.Old x)))=>match RadixRAMTreeWidth.identify x with Some(RadixOperandWidth.Ready true)=>true|_=>false end|_=>false end.
Definition isc (s:RadixRAMTreeJobUnion.label):=match s with RadixPoolMerge.R(RadixPoolMerge.L(RadixRAMTreeSerial.Core(RadixRAMTreeWidth.Old RadixOrdinaryRawHost.Context)))=>true|_=>false end.
Lemma data_ref h:view(data h)=Some h. Proof. reflexivity. Qed.
Lemma data_inv p h:view p=Some h->p=data h.
Proof. unfold view;destruct p as[p|[s|q]];try discriminate;destruct s as[x| | | |];try discriminate;intro V;pose proof(@RadixRAMTreeSerial.known_data x h V)as E;change(RadixPoolMerge.R(RadixPoolMerge.L(RadixRAMTreeSerial.Core x))=data h);rewrite E;reflexivity. Qed.
Lemma ready_inv p:isr p=true->p=ready.
Proof. unfold isr;destruct p as[p|[s|q]];try discriminate;destruct s as[[x|c]| | | |];try discriminate;destruct(RadixRAMTreeWidth.identify x)as[[|v|b|s d]|]eqn:E;try discriminate;destruct b;try discriminate;intros _;pose proof(@RadixRAMTreeWidth.known x(RadixOperandWidth.Ready true)E)as X;change(RadixPoolMerge.R(RadixPoolMerge.L(RadixRAMTreeSerial.Core(RadixRAMTreeWidth.Old x)))=ready);rewrite <-X;reflexivity. Qed.
Lemma ctx_inv p:isc p=true->p=ctx.
Proof. unfold isc;destruct p as[p|[s|q]];try discriminate;destruct s as[[x|c]| | | |];try discriminate;destruct x;try discriminate;reflexivity. Qed.
Lemma data_pos h:RadixRAMTreeJobUnion.pos(data h)=true. Proof. reflexivity. Qed.
Lemma data_aux h:RadixRAMTreeJobUnion.aux(data h)=NetWords.arity h. Proof. reflexivity. Qed.
Lemma gate_pos s:RadixRAMTreeJobUnion.pos(gate s)=RadixRAMTreeReclaim.pos s. Proof. unfold gate;rewrite RadixRAMTreeJobUnion.sign,RadixRAMTreeUnion.right_pos;reflexivity. Qed.
Lemma gate_aux s:RadixRAMTreeJobUnion.aux(gate s)=RadixRAMTreeReclaim.aux s. Proof. unfold gate;rewrite RadixRAMTreeJobUnion.arity,RadixRAMTreeUnion.right_aux;reflexivity. Qed.
Lemma free c:RadixRAMTreeJobUnion.table c ready ctx=None. Proof. reflexivity. Qed.
Definition label:=@RadixRAMTreeBridge.label RadixRAMTreeJobUnion.label.
Definition pos:=RadixRAMTreeBridge.pos RadixRAMTreeJobUnion.pos. Definition aux:=RadixRAMTreeBridge.aux RadixRAMTreeJobUnion.aux.
Definition table c:=RadixRAMTreeBridge.table RadixRAMTreeJobUnion.pos RadixRAMTreeJobUnion.aux(RadixRAMTreeJobUnion.table c)data view isr isc gate.
Definition old:=@RadixRAMTreeBridge.base RadixRAMTreeJobUnion.label. Definition read s:=old(prior s). Definition queue s:=old(gate s).
Definition ordinary s:=old(RadixRAMTreeJobUnion.before s).
Lemma older c p n g:RadixRAMTreeJobUnion.table c p n=Some g->table c(old p)(old n)=Some(place old g).
Proof. apply(@RadixRAMTreeBridge.base_hit _ RadixRAMTreeJobUnion.pos RadixRAMTreeJobUnion.aux(RadixRAMTreeJobUnion.table c)data view isr isc gate). Qed.
Lemma serial_hit c p n g:RadixRAMTreeSerial.rules c p n=Some g->table c(read p)(read n)=Some(place read g).
Proof. intro Hit;pose proof(@RadixRAMTreeUnion.left_rules c p n)as Eq;rewrite Hit in Eq;pose proof(@RadixRAMTreeJobUnion.backend_hit c _ _ _ Eq)as K0;pose proof(@older c _ _ _ K0)as K;rewrite !place_twice in K;exact K. Qed.
Lemma queue_hit c p n g:RadixRAMTreeReclaim.table p n=Some g->table c(queue p)(queue n)=Some(place queue g).
Proof. intro Hit;pose proof(@RadixRAMTreeUnion.right_rules c p n)as Eq;rewrite Hit in Eq;pose proof(@RadixRAMTreeJobUnion.backend_hit c _ _ _ Eq)as K0;pose proof(@older c _ _ _ K0)as K;rewrite !place_twice in K;exact K. Qed.
Lemma ordinary_hit c p n g:RadixOrdinaryJobHost.table p n=Some g->table c(ordinary p)(ordinary n)=Some(place ordinary g).
Proof. intro Hit;pose proof(@RadixRAMTreeJobUnion.job_rules c p n)as Eq;rewrite Hit in Eq;pose proof(@older c _ _ _ Eq)as K;rewrite place_twice in K;exact K. Qed.
Lemma queue_pol s:pos(queue s)=RadixRAMTreeReclaim.pos s. Proof. apply gate_pos. Qed.
Lemma input_pol s:pos(read s)=RadixRAMTreeSerial.positive s. Proof. change(RadixRAMTreeJobUnion.pos(RadixRAMTreeJobUnion.after(RadixRAMTreeUnion.left s))=RadixRAMTreeSerial.positive s);rewrite RadixRAMTreeJobUnion.sign;reflexivity. Qed.
Lemma input_aux s:aux(read s)=RadixRAMTreeSerial.arity s. Proof. change(RadixRAMTreeJobUnion.aux(RadixRAMTreeJobUnion.after(RadixRAMTreeUnion.left s))=RadixRAMTreeSerial.arity s);rewrite RadixRAMTreeJobUnion.arity;reflexivity. Qed.
Lemma input_arity s:aux(queue s)=RadixRAMTreeReclaim.aux s. Proof. apply gate_aux. Qed.
Theorem signature c:rules_well_formed pos aux(table c)(Nat.max(Nat.max 32(Nat.max(12+c)20))32).
Proof. apply(@RadixRAMTreeBridge.signature _ RadixRAMTreeJobUnion.pos RadixRAMTreeJobUnion.aux(RadixRAMTreeJobUnion.table c)data view ready ctx isr isc gate data_inv data_pos data_aux gate_pos gate_aux eq_refl eq_refl eq_refl eq_refl ready_inv ctx_inv _ (RadixRAMTreeJobUnion.signature c)). Qed.
Print Assumptions signature.
Print Assumptions serial_hit.
Print Assumptions queue_hit.
