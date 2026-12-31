From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetCircuit NetInput NetDispatcher NetProbeRollback PRAMSourceTape PRAMPatternRules PRAMPatternSelection PRAMCodePattern RAMSourceContexts RAMSourceApplicationRules RAMSourceCompiler PRAMState.
Import ListNotations.
Definition exit_row:patch:=(ready(Wire 0),Wire 0).
Definition another:=RAMSourceCompiler.stock.
Inductive stage:=command|answer.
Inductive state:=running(k:stage)(phase:NetDispatcher.state)|finished(program:tree)|stopped.
Definition initial ps extra tape:=running command(search another(start_node ps extra tape)).
Definition step s:=match s with running command(found x)=>running command(search another x)|running command(miss x)=>running answer(search[exit_row]x)
 |running answer(found p)=>finished p|running answer(miss _)=>stopped|running k p=>running k(NetDispatcher.step p)|_=>s end.
Inductive steps:state->nat->state->Prop:=idle s:steps s 0 s|next s t n:steps(step s)n t->steps s(S n)t.
Lemma link s i t:steps s i t->forall n u,steps t n u->steps s(i+n)u. Proof. induction 1;intros;cbn;auto using steps. Qed.
Lemma stable s n t:(exists x,s=found x \/s=miss x)->NetDispatcher.steps s n t->t=s.
Proof. intros [x [A|A]];subst s;revert t;induction n;intros t T;inversion T;subst;auto. Qed.
Lemma relay k s n t:NetDispatcher.steps s n t->exists j,j<=n /\steps(running k s)j(running k t).
Proof. induction 1 as [s|s t n T [j [J Go]]];[exists 0;split;[lia|constructor]|]. destruct s as [stock x|p ps code seen ts vs|ps seen ts vs|x|x].
 4:pose proof(stable (found x)n t ltac:(exists x;left;reflexivity) T)as ->;exists 0;split;[lia|constructor].
 4:pose proof(stable (miss x)n t ltac:(exists x;right;reflexivity) T)as ->;exists 0;split;[lia|constructor].
 all:exists(S j);split;[lia|apply next;destruct k;exact Go]. Qed.
Lemma exit_linear:linear exit_row. Proof. vm_compute;split;repeat constructor;simpl;tauto. Qed.
Lemma exit_apart:forallb(fun p=>incompatible(fst p)(fst exit_row))another=true. Proof. vm_compute;reflexivity. Qed.
Lemma ready_exit x:realizes exit_row(ready x)x. Proof. exists[x];split;reflexivity. Qed.
Lemma no_step_at_exit stock x:Forall linear stock->forallb(fun p=>incompatible(fst p)(fst exit_row))stock=true->NetDispatcher.first stock(ready x)=None.
Proof. induction 1 as [|p ps L List IH];intros O;[reflexivity|]. apply andb_true_iff in O as [A O];cbn [NetDispatcher.first];destruct(choose p(ready x))as [y|]eqn:C;[|now apply IH].
 destruct(choose_sound _ _ _ L C)as [env [E _]];exfalso;eapply(apart _ _ A env [x]);exact E. Qed.
Lemma evaluation stock x y n:Forall linear stock->orthogonal stock=true->stock=another->RAMSourceContexts.path stock x n y->
 exists j,j<=(fee another+1)*n /\steps(running command(search another x))j(running command(search another y)).
Proof. intros L O -> Path;induction Path as [x|x z y n p P R Tail [k [K More]]];[exists 0;split;[lia|constructor]|].
 destruct(search_exact another x)as [i [I A]];rewrite(selection _ L O _ _ _ P R)in A;destruct(relay command _ _ _ A)as [j [J Go]];
 exists(j+S k);split;[rewrite Nat.mul_succ_r;lia|eapply link;[exact Go|apply next;exact More]]. Qed.
Definition cost:=fee another+fee[exit_row]+4.
Lemma stopped_at p:exists j,j<=cost /\steps(running command(search another(ready p)))j(finished p).
Proof. destruct(search_exact another(ready p))as [v [V T]];rewrite(no_step_at_exit _ _ linear_stock exit_apart)in T;destruct(relay command _ _ _ T)as [a [A X]];
 destruct(search_exact [exit_row](ready p))as [w [W R]];cbn [NetDispatcher.first] in R;rewrite(choose_exact _ _ _ exit_linear(ready_exit p))in R;destruct(relay answer _ _ _ R)as [b [B Y]];
 exists(a+S(b+1));split;[unfold cost;lia|eapply link;[exact X|apply next;eapply link;[exact Y|apply next,idle]]]. Qed.
Theorem application ports extra cs h w:Forall(fun c=>destination c<ports)cs->exists n,
 steps(initial(port_node ports)(port_node extra)(commands cs))n(finished(encode(NetInput.application ports h extra w cs 334))) /\
 n<=cost*(extra+ports+8+((ports+3)^2+20)*agents(commands cs)).
Proof. intro F;destruct(RAMSourceCompiler.application ports extra cs h w F)as [n [P N]];destruct(evaluation another _ _ _ linear_stock unique_stock eq_refl P)as [j [J Go]];
 destruct(stopped_at(encode(NetInput.application ports h extra w cs 334)))as [k [K End]];exists(j+k);split;[eapply link;eassumption|].
 assert(A:fee another+1<=cost)by(unfold cost;lia);assert(D:(fee another+1)*n<=cost*n)by(now apply Nat.mul_le_mono_r);assert(B:n+1<=extra+ports+8+((ports+3)^2+20)*agents(commands cs))by lia;
 assert(E:cost*(n+1)<=cost*(extra+ports+8+((ports+3)^2+20)*agents(commands cs)))by(now apply Nat.mul_le_mono_l);rewrite Nat.mul_add_distr_l,Nat.mul_1_r in E;lia. Qed.
