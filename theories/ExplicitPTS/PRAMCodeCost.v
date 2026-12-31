From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetInput NetDispatchCompiled NetDispatcher NetDispatchSites PRAMState PRAMSourceTape PRAMCodePattern
 PRAMDispatchSubstitution PRAMDispatchTemplates PRAMDispatchLocal PRAMCompiledLocal RAMSourceApplicationRules.
Import ListNotations.
Definition sum:=fold_right Nat.add 0.
Lemma sum_app xs ys:sum(xs++ys)=sum xs+sum ys. Proof. induction xs;cbn [sum fold_right List.app Nat.add];lia. Qed.
Lemma sum_permutation xs ys:Permutation xs ys->sum xs=sum ys. Proof. induction 1;cbn [sum fold_right];lia. Qed.
Definition mass env i:=agents(nth i env Nil).
Lemma plugged t env:agents(plug env t)=agents t+sum(map(mass env)(wires t)).
Proof. induction t;cbn [plug agents wires map sum fold_right];try reflexivity;
 rewrite ?map_app,?sum_app,?IHt,?IHt1,?IHt2,?IHt3;unfold mass;lia. Qed.
Lemma plugged_roots ts env:sum(map agents(map(plug env)ts))=sum(map agents ts)+sum(map(mass env)(flat_map wires ts)).
Proof. induction ts;cbn [map flat_map sum fold_right];rewrite ?IHts,?map_app,?sum_app,?plugged;lia. Qed.
Lemma placed s env:size(substitute env s)=size s+sum(map(mass env)(edges s)).
Proof. unfold size,edges;rewrite root_map;apply plugged_roots. Qed.
Definition state_size s:=match s with running _ v=>size v|finished t=>agents t|stopped=>0 end.
Definition growth:=1+created(pool NetDispatchCompiled.command)+created(pool answer).
Lemma each k:created(pool k)<=growth. Proof. destruct k;unfold growth;lia. Qed.
Lemma unit s t:contraction s t->state_size t<=state_size s+growth.
Proof.
 intros R;destruct R as [k s h env t I Cap Eq Entry Act|x|x|x].
 1:{ destruct(linear_rule _ _ _ _ I Eq)as [P B];pose proof(placed (template (NetDispatchSites.site s) h) env)as F;
   rewrite Entry in F;cbn [state_size];rewrite placed,F.
   assert(S:sum(map(mass env)(edges t))=sum(map(mass env)(edges(template(NetDispatchSites.site s)h))) )by(apply sum_permutation,Permutation_map,P).
   rewrite S;pose proof(each k);lia. }
 all: cbn [state_size size roots map fold_right];lia.
Qed.
Lemma accumulated s n t:PRAMCompiledLocal.trace s n t->state_size t<=state_size s+n*growth.
Proof. induction 1;[lia|pose proof(unit _ _ H);rewrite Nat.mul_succ_l;lia]. Qed.
Lemma port_agents n:agents(port_node n)=S n. Proof. induction n;cbn;congruence. Qed.
Definition allowance ports extra cs:=cost*(extra+ports+8+((ports+3)^2+20)*agents(commands cs)).
Theorem syntax_size ports extra cs h w:Forall(fun c=>destination c<ports)cs->
 agents(encode(NetInput.application ports h extra w cs 334))<=ports+extra+agents(commands cs)+10+allowance ports extra cs*growth.
Proof. intro P;destruct(PRAMCompiledLocal.application ports extra cs h w P)as [n [Run N]];pose proof(accumulated _ _ _ Run)as Price.
 change(agents(encode(NetInput.application ports h extra w cs 334))<=
 agents(start_node(port_node ports)(port_node extra)(commands cs))+0+n*growth)in Price.
 unfold start_node,PRAMPatternRules.packed in Price;cbn [agents port_node chain]in Price;rewrite !port_agents in Price.
 assert(B:n*growth<=allowance ports extra cs*growth)by(apply Nat.mul_le_mono_r,N);lia. Qed.
