From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetVector Serial RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixArchiveFields RadixVerdictFeed RadixFinalMeet RadixDirectorySpace RadixGroundPorts.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Lemma slot_mass {S:Set}(xs:list(term S unit)) n:agents(RadixArchiveFields.slot xs n)<=fold_right Nat.add 0(map agents xs).
Proof. revert n;induction xs as[|x xs IH];intros[|n];cbn[RadixArchiveFields.slot nth agents map fold_right];try lia;specialize(IH n);exact(Nat.le_trans _ _ _ IH(Nat.le_add_l _ _)). Qed.
Lemma child_mass {S:Set}n(x:term S unit):agents(RadixArchiveFields.child n x)<=agents x.
Proof. destruct x as[u|k xs];[reflexivity|cbn[RadixArchiveFields.child agents];pose proof(slot_mass xs n);lia]. Qed.
Lemma owned_closed {S A:Set} p a cap(t:term S A):
 RadixPositiveErase.owned p a cap t=true->RAMPortGraph.names t=[].
Proof. induction t using terms;[discriminate|cbn [RadixPositiveErase.owned RAMPortGraph.names];rewrite !andb_true_iff;intros[_ Good]].
 induction H as[|x xs One All IH];[reflexivity|cbn[forallb]in Good;apply andb_true_iff in Good as[Member Rest];cbn[flat_map];now rewrite(One Member),(IH Rest)]. Qed.
Section Bounds.
Variable b:nat.
Local Abbreviation T:=(RadixFinalPorts.label b).
Local Abbreviation j:=(@RadixFinalPorts.source b).
Local Abbreviation own:=(RadixPositiveErase.owned (@RadixFinalPorts.pos b)(@RadixFinalPorts.aux b)4).
Local Abbreviation weigh:=(@agents T unit).
Local Abbreviation f q:=(5+NetBits.width(S b)q).
Local Abbreviation raw q lib m rs rr bank:=(size(RadixMasterSocket.launch b q lib m rs rr bank)).
Lemma inert {H:Set}(incl:T->H)(bind:unit->term H unit)q lib m rs rr bank:
 sub_term bind(rename incl(RadixArchiveFields.archive b q lib m rs rr bank))=
 rename incl(RadixArchiveFields.archive b q lib m rs rr bank).
Proof. apply RadixGroundPorts.inert;apply(@owned_closed _ _ (@RadixFinalPorts.pos b)(@RadixFinalPorts.aux b)4),RadixArchiveFields.positive. Qed.
Lemma saved_mass q lib m rs rr bank n:agents(RadixArchiveFields.slot(RadixArchiveFields.saved b q lib m rs rr bank)n)<=raw q lib m rs rr bank.
Proof. eapply Nat.le_trans;[apply slot_mass|apply RadixMasterErase.retained_mass]. Qed.
Lemma st_mass q lib m rs rr bank:agents(RadixArchiveFields.st b q lib m rs rr bank)<=raw q lib m rs rr bank.
Proof. set(w:=NetBits.width(S b)q);set(k:=S(S(S w)));set(held:=RadixMasterSocket.keep b k lib m rs rr bank).
 change(agents(RadixArchiveFields.child 8 held)<=raw q lib m rs rr bank).
 pose proof(child_mass 8 held)as Small. unfold RadixMasterSocket.launch;cbv zeta.
 eapply Nat.le_trans;[exact Small|];eapply Nat.le_trans;[|apply RadixMasterErase.launch_parts];apply Nat.le_add_l. Qed.
(** Every field of the original Stored packet, including the two directories
    subsequently extracted by the typing controller, is covered by this bound. *)
Theorem original_field q lib m rs rr bank n:agents(RadixArchiveFields.child n(RadixArchiveFields.st b q lib m rs rr bank))<=raw q lib m rs rr bank.
Proof. eapply Nat.le_trans;[apply child_mass|apply st_mass]. Qed.
Theorem original_fields q lib m rs rr bank:
 fold_right Nat.add 0(map agents(firstn 9(RadixParkGarbage.children(RadixArchiveFields.st b q lib m rs rr bank))))<=raw q lib m rs rr bank.
Proof. eapply Nat.le_trans;[apply RadixMasterErase.prefix_mass|].
 eapply Nat.le_trans;[|apply st_mass];destruct(RadixArchiveFields.st b q lib m rs rr bank);cbn[RadixParkGarbage.children agents map fold_right];lia. Qed.
Lemma words_n {S:Set}(i:RadixChoicePorts.label->S) k bs:agents(rename i(@RadixChoiceWords.rawword unit k bs))=1+length bs.
Proof. rewrite count_ports;induction bs;[reflexivity|cbn [RadixChoiceWords.rawword RadixChoicePorts.r agents map fold_right length];lia]. Qed.
Lemma field_count f n:weigh(RadixArchiveFields.field b f n)=S f.
Proof. unfold RadixArchiveFields.field,RadixIndexWiring.field,RadixChoiceWords.field;rewrite words_n,digits_length;reflexivity. Qed.
Lemma package_cost q lib m rs rr bank:RadixCatalog.operands_size(RadixOperands.file_operands lib)<=q->
 weigh(RadixArchiveFields.slot(RadixArchiveFields.data b q lib m rs rr bank)1)<=160*(q+1)*(f q).
Proof. intro Fit;unfold RadixArchiveFields.data;rewrite RadixArchiveFields.mapped_slot,count_ports;unfold RadixIndexSerial.retained,RadixArchiveFields.slot;cbv zeta;cbn [app nth];rewrite count_ports.
 pose proof(@RadixMasterErase.package_bound unit (S b) q (RadixOperands.file_operands lib)(repeat false(NetBits.width(S b)q))ltac:(lia)Fit(repeat_length _ _))as W.
 replace(f q)with(NetBits.width(S b)q+5)by lia;exact W. Qed.
Lemma parts q lib m rs rr bank:RadixCatalog.operands_size(RadixOperands.file_operands lib)<=q->
 let a:=raw q lib m rs rr bank+160*(q+1)*(f q) in
 Forall(fun x=>weigh x<=a)(RadixArchiveFields.scraps(RadixArchiveFields.data b q lib m rs rr bank)).
Proof. intros Fit a;rewrite RadixArchiveFields.selected,!Forall_app,!Forall_map.
 assert(U:forall n,agents(rename j(RadixArchiveFields.child n(RadixArchiveFields.st b q lib m rs rr bank)))<=a)
 by(intro;rewrite count_ports;apply Nat.le_trans with(m:=raw q lib m rs rr bank);[apply original_field|apply Nat.le_add_r]).
 assert(V:forall n,agents(rename j(RadixArchiveFields.child n(RadixArchiveFields.slot(RadixArchiveFields.saved b q lib m rs rr bank)8)))<=a)
 by(intro;rewrite count_ports;eapply Nat.le_trans;[apply child_mass|];eapply Nat.le_trans;[apply saved_mass|apply Nat.le_add_r]).
 assert(S0:forall n,agents(rename j(RadixArchiveFields.slot(RadixArchiveFields.saved b q lib m rs rr bank)n))<=a)
 by(intro;rewrite count_ports;eapply Nat.le_trans;[apply saved_mass|apply Nat.le_add_r]).
 assert(P:weigh(RadixArchiveFields.slot(RadixArchiveFields.data b q lib m rs rr bank)1)<=a)
 by(eapply Nat.le_trans;[apply package_cost,Fit|apply Nat.le_add_l]).
 repeat first[exact P|apply U|apply V|apply S0|split|constructor]. Qed.
Lemma pack_size x y:weigh(@RadixArchiveFields.pack b x y)=1+weigh x+weigh y.
Proof. cbn[RadixArchiveFields.pack agents fold_right map];lia. Qed.
Lemma folded_bound xs o a:Forall(fun x=>weigh x<=a)xs->weigh(fold_right(@RadixArchiveFields.pack b)o xs)<=length xs*(1+a)+weigh o.
Proof. induction 1;[reflexivity|cbn[fold_right length];rewrite pack_size;nia]. Qed.
Theorem archive_bound q lib m rs rr bank:RadixCatalog.operands_size(RadixOperands.file_operands lib)<=q->
 weigh(RadixArchiveFields.archive b q lib m rs rr bank)<=
 15*(1+raw q lib m rs rr bank+160*(q+1)*(f q))+2*(f q)+3.
Proof. intro Fit;unfold RadixArchiveFields.archive,RadixArchiveFields.rawarchive;cbv zeta.
 eapply Nat.le_trans;[apply folded_bound,parts,Fit|];rewrite pack_size,!field_count;change(length(RadixArchiveFields.scraps(RadixArchiveFields.data b q lib m rs rr bank)))with 15;lia. Qed.
Theorem linear:exists C,forall q lib m rs rr bank,let n:=Serial.bits(S b)q in
 RadixCatalog.operands_size(RadixOperands.file_operands lib)<=q->
 raw q lib m rs rr bank<=RadixMasterSpace.raw_cap b n->
 weigh(RadixArchiveFields.archive b q lib m rs rr bank)<=C*(n+1).
Proof. set(M:=24*1000*(b+6));set(R:=(24+S b)*(13*2800+5000*(S b)+4000));exists(15*(b+12+2*R)+17*M+3).
 intros q lib m rs rr bank n Fit Cap;pose proof(@archive_bound q lib m rs rr bank Fit)as Total.
 pose proof(@RadixVerdictFeed.work_per_stream b q)as Max;fold n M in Max.
 assert(Raw:raw q lib m rs rr bank<=(b+10+2*R)*(n+1)).
 { unfold RadixMasterSpace.raw_cap in Cap;rewrite Nat.mul_assoc in Cap;fold R in Cap.
   clear -Cap;clearbody R n;nia. }
 assert(Q:160*(q+1)*(f q)<=M*(n+1)).
 { eapply Nat.le_trans;[|exact Max];change(160*(q+1)*(5+NetBits.width(S b)q)<=2000*(q+1)*(NetBits.width(S b)q+5)).
   rewrite Nat.add_comm with(n:=5);apply Nat.mul_le_mono_r,Nat.mul_le_mono_r;lia. }
 assert(F:f q<=M*(n+1))by(eapply Nat.le_trans;[|exact Q];rewrite <-Nat.mul_1_l at 1;apply Nat.mul_le_mono_r;lia).
 clear -Total Raw Q F;clearbody n R M;nia. Qed.
Theorem with_directories:exists C,forall q lib m rs rr bank marker rows,
 let n:=Serial.bits(S b)q in let f:=f q in let db:=RadixChoicePresence.db f rows in
 RadixCatalog.operands_size(RadixOperands.file_operands lib)<=q->
 raw q lib m rs rr bank<=RadixMasterSpace.raw_cap b n->
 Forall(RadixChoiceBuild.width_ok f)rows->RadixChoiceBuild.mass rows<=2*q->length marker<=f->
 @RadixFinalMeet.mass b unit f(fst db)(snd db)marker(RadixArchiveFields.archive b q lib m rs rr bank)<=C*(n+1).
Proof. destruct linear as[K Cost];set(M:=24*1000*(b+6));exists(K+M+8).
 intros q lib m rs rr bank marker rows n f0 db Fit Space Width N Key.
 pose proof(@Cost q lib m rs rr bank Fit Space)as Archive;fold n in Archive.
 pose proof(@RadixDirectorySpace.stored f0 rows Width)as U;fold db in U.
 unfold RadixDirectorySpace.mass,RadixDirectorySpace.size_ in U;rewrite RadixFinalMeet.masses.
 pose proof(@RadixVerdictFeed.work_per_stream b q)as Max;fold n M in Max.
 assert(S:(6*f0+3)*(2*q)+2*f0<=2000*(q+1)*(NetBits.width(S b)q+5))by(unfold f0;nia).
 assert(D:(6*f0+3)*RadixChoiceBuild.mass rows<=(6*f0+3)*(2*q))by(now apply Nat.mul_le_mono_l).
 clear -Archive U Key Max S D;rewrite !Nat.mul_add_distr_r;lia. Qed.
Lemma key_length width m rs u:RadixInternKeys.valid width m rs->length(RadixClassGroups.name width rs u)<=width.
Proof. intro Valid;unfold RadixClassGroups.name;destruct(find _ rs)as[row|]eqn:E;[|cbn;lia].
 apply find_some in E as[InRow _];pose proof(proj1(Forall_forall _ _)(RadixInternKeys.rows_sized Valid)row InRow)as L;change(length(RadixInternKeys.name row)<=width);now rewrite L. Qed.
Theorem catalog:exists C,forall q lib m rs rr bank,
 let f:=f q in let os:=RadixOperands.file_operands lib in let pin:=RadixCatalog.operands_size os in
 let n:=Serial.bits(S b)q in let rows:=RadixChoicePresence.full f rs os in let db:=RadixChoicePresence.db f rows in
 RadixInternKeys.valid f m rs->Forall(RadixForestCatalog.admissible f rs(RadixCapacity.cap pin))(RadixCatalog.located 0 os)->pin<=q->
 raw q lib m rs rr bank<=RadixMasterSpace.raw_cap b n->RadixChoiceBuild.mass rows<=2*q->
 @RadixFinalMeet.mass b unit f(fst db)(snd db)(RadixClassGroups.name f rs AdaptiveMarker.marker)(RadixArchiveFields.archive b q lib m rs rr bank)<=C*(n+1).
Proof. destruct with_directories as[C Bound];exists C;intros q lib m rs rr bank f0 os pin n rows db Good Adm Pin Cap W.
 eapply Bound;[exact Pin|exact Cap|exact(proj1(@RadixChoiceGeometry.table_valid f0 m rs pin(RadixCapacity.cap pin)(RadixCatalog.located 0 os)Good Adm))|exact W|apply(@key_length f0 m rs _ Good)]. Qed.
End Bounds.
Print Assumptions original_fields.
Print Assumptions linear.
Print Assumptions with_directories.
Print Assumptions catalog.
