From Stdlib Require Import Arith.PeanoNat List Bool.
From PTSrk.ExplicitPTS Require Import NetWords NetCircuit NetInput NetSourceCommand PRAMState PRAMSourceTape PRAMPatternRules
 PRAMPatternSelection PRAMCodePattern PRAMSourceCommandRules RAMSourceContexts RAMSourceScheduleRules RAMSourceApplicationRules.
Import ListNotations.
Definition stock:=RAMSourceApplicationRules.stock PRAMSourceCommandRules.stock.
Theorem linear_stock:Forall linear stock.
Proof. exact(RAMSourceApplicationRules.static _ PRAMSourceCommandRules.static_rules). Qed.
Theorem unique_stock:orthogonal stock=true.
Proof. vm_compute;reflexivity. Qed.
Lemma commands_available:command_bound PRAMSourceCommandRules.stock.
Proof. unfold command_bound;intros;now apply PRAMSourceCommandRules.emit_command. Qed.
Theorem application ports extra cmds h w:Forall(fun c=>destination c<ports)cmds->exists n,
 path stock(start_node(port_node ports)(port_node extra)(commands cmds))n(ready(encode(NetInput.application ports h extra w cmds 334))) /\
 n<=extra+ports+6+((ports+3)^2+20)*agents(commands cmds).
Proof. apply(RAMSourceApplicationRules.generated_application _ commands_available). Qed.
