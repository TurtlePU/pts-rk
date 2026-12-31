From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU NetVector NetProgram NetStore NetTemplate NetCompileTemplate NetPrecision NetFrameWidth.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes FrameDriver PRAMProgram PRAMState PRAMScan BankLayout.
Import ListNotations.

(** The catalogue ends at opcode 57. Three template parameters above
    that range name the row count, final row, and scan stride. *)
Definition row_parameter:=61.
Definition last_parameter:=62.
Definition stride_parameter:=63.
Definition binding n last stride i:=match i-60 with 1=>n|2=>last|3=>stride|_=>i end.
Definition immediate i:=match i-60 with 1=>Immediate 0|2=>Immediate 1|3=>Immediate 2|_=>Fixed(NetCircuit.Op(NetCircuit.BroadcastWord(numeral i))) end.
Definition fields n last stride:=[numeral n;numeral last;numeral stride].
Lemma binding_fixed n last stride x:x<=58->binding n last stride x=x.
Proof. intro X;unfold binding;replace(x-60) with 0 by lia;reflexivity. Qed.
Lemma template_bound n last stride i:expand(immediate i)(fields n last stride)=NetCircuit.Op(NetCircuit.BroadcastWord(numeral(binding n last stride i))).
Proof. unfold immediate,binding,fields;destruct(i-60) as [|[|[|[|j]]]];reflexivity. Qed.
Lemma immediate_valid i:proper(immediate i)3.
Proof. unfold immediate;destruct(i-60) as [|[|[|[|j]]]];cbn;auto with arith. Qed.
Lemma fields_renamed f n ks :f 0=0->f 1=1 ->(forall k,f(klass k)=klass k)->
  rename_program f (fields_code n ks)=fields_code(f n) ks.
Proof. intros Z O K;induction ks;cbn [fields_code reject test headerE kindE ltE negE eqE andE rename_program rename_expr];now rewrite ?Z,?O,?K,?IHks. Qed.
Lemma choices_renamed f n ts:(forall i,i<=58 ->f i=i)->rename_program f (choose ts (fun t=>fields_code n(snd(layout t))))=
  choose ts(fun t=>fields_code(f n)(snd(layout t))).
Proof. intros F;induction ts;cbn [choose reject eqE rename_program rename_expr];rewrite ?IHts,?fields_renamed,?F by (try destruct a;try destruct k;cbn;lia);try reflexivity.
  f_equal;apply fields_renamed;[apply F;lia|apply F;lia|intro k;apply F;destruct k;cbn;lia]. Qed.
Lemma framing_renamed f n k:(forall i,i<=58->f i=i)->rename_program f(program_for n k)=program_for(f n)k.
Proof. intros F;unfold program_for,root_code,local_code;cbn [rename_program rename_expr headerE ltE kindE andE negE eqE plusE reject];
  rewrite choices_renamed by exact F;rewrite (F 0 ltac:(lia)),(F 1 ltac:(lia)),(F (klass k) ltac:(destruct k;cbn;lia));reflexivity. Qed.
Definition prefix_nodes k:=[decode_tag row_parameter;decode_end row_parameter;decode_arg row_parameter;frame row_parameter k].
Definition command_site c:=symbolic_command 6 immediate c.
Definition prefix_sites k:=map command_site(prefix_nodes k).
Lemma prefix_value k n last stride w:map (fun r=>expand r (fields n last stride))(prefix_sites k)=
  map(command_code 6 w)(prepared n k).
Proof. unfold prefix_sites,prefix_nodes,prepared,columns;cbn [map List.app];unfold command_site;
  repeat rewrite (symbolic_command_value _ immediate (binding n last stride) _ w _ eq_refl (template_bound n last stride)).
  assert (D:rename_program(binding n last stride)decode=decode).
  { apply rename_id_prog;intros i I;apply binding_fixed;assert(constants decode<=58) by (vm_compute;lia);lia. }
  assert (Tag: rename_command (binding n last stride)(decode_tag row_parameter)=decode_tag n).
  { change (Command n 0 0 1 (rename_program(binding n last stride)decode)=Command n 0 0 1 decode);now rewrite D. }
  assert (Fr:rename_command(binding n last stride)(frame row_parameter k)=frame n k).
  { change(Command n 1 2 4 (rename_program(binding n last stride)(program_for row_parameter k))=Command n 1 2 4(program_for n k));rewrite framing_renamed by apply binding_fixed;reflexivity. }
  rewrite Tag,Fr;reflexivity. Qed.
Definition scanning:=Command row_parameter 4 4 4 (scan_code stride_parameter).
Definition scan_site:=command_site scanning.
Lemma scan_value n last j w:expand scan_site(fields n last (2^j))=command_code 6 w(add_round n 4 j).
Proof. unfold scan_site,command_site;rewrite (symbolic_command_value _ immediate (binding n last (2^j)) _ w _ eq_refl (template_bound _ _ _));reflexivity. Qed.
Definition final_site (yes:bool):=command_site(Command 1 4 4 5 (if yes then result_code (S last_parameter) else Publish Lane(Const 0))).
Lemma final_value words n stride w :n=words/4 ->expand(final_site((words mod 4=?0)&&negb(n=?0)))(fields n (n-1) stride)=command_code 6 w(finish words n).
Proof. intros E;unfold final_site,command_site;rewrite (symbolic_command_value _ immediate (binding n (n-1) stride) _ w _ eq_refl (template_bound _ _ _));
  unfold finish;destruct(words mod 4=?0),n;cbn [Nat.eqb negb andb];try reflexivity;replace (S n-1) with n by lia;reflexivity. Qed.
Lemma present_sites k:Forall (fun t=>proper t 3)(prefix_sites k) /\proper scan_site 3 /\forall b,proper(final_site b) 3.
Proof. split;[unfold prefix_sites,prefix_nodes;cbn [map];repeat apply Forall_cons;first [apply Forall_nil|apply symbolic_command_proper,immediate_valid]|split;intros;apply symbolic_command_proper,immediate_valid]. Qed.
Definition stamp k:=fold_right Nat.max 1 (map sites(prefix_sites k++[scan_site;final_site true;final_site false])).
Lemma stamp_max {A} (f:A->nat) xs a:In a xs->f a<=fold_right Nat.max 1(map f xs).
Proof. induction xs;cbn;[tauto|intros [<-|I];[lia|specialize(IHxs I);lia]]. Qed.
