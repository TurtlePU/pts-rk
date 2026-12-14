From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetControl NetGates PRAMProgram PRAMSourceTape PRAMGeneratorMachine
 RAMScalarKernel RAMScalarLocality RAMScalarRules RAMScalarTrace RAMScalarCorrect RAMScalarReachable.
Import ListNotations.
Inductive chip:=machine_cell (g:RAMScalarRules.net)|backend(r:reply)(return_wires:list tree)(t:task)|finished(x:tree)|stalled.
Definition attach r regs t:=match t with Done xs=>machine_cell(meet(resume r)(packet xs)regs)|_=>backend r regs t end.
Definition work p x:=match p with alu op=>Job(Compute op)x []|copy=>duplicate x|trim=>cell_operation Normalize x end.
Definition route g:=match g with
 |meet _ _ _=>machine_cell g|settled answer [x]=>finished x|settled RAMScalarRules.counting[x;y]=>machine_cell(meet count x [y])
 |settled RAMScalarRules.expanding[x;y]=>machine_cell(meet RAMScalarRules.expand x [y])
 |settled descending[x;st]=>machine_cell(meet RAMScalarRules.down x [st])|settled ascending[x;st]=>machine_cell(meet RAMScalarRules.up st [x])
 |settled(send p r)(x::regs)=>attach r regs(work p x)|_=>stalled end.
Definition admitted op x:=machine_cell(entry op x).
Definition observe c:=match c with finished x=>Some x|_=>None end.
Definition advance c:=match c with machine_cell g=>match fire g with Some v=>(route v,1)|_=>(c,0)end
 |backend r regs t=>let '(v,w):=NetControl.tick t in (attach r regs v,w)|_=>(c,0)end.
Definition physical_machine:=Engine chip admitted observe advance.
Definition location s:=match s with
 |out x=>finished x|count_bits x y=>machine_cell(meet count x [y])
 |RAMScalarKernel.expand x y=>machine_cell(meet RAMScalarRules.expand x [y])
 |RAMScalarKernel.down x st=>machine_cell(meet RAMScalarRules.down x [chain st])|RAMScalarKernel.up x st=>machine_cell(meet RAMScalarRules.up (chain st)[x])
 |compute k t=>attach(active k)(carry k)t end.
Lemma project_route s g:project s=Some g->route g=location s.
Proof.
 destruct s;cbn [project];try solve[intros E;inversion E;reflexivity];destruct t;
 repeat match goal with |- context[match ?x with _=>_ end=Some _]=>destruct x end;
 cbn [project];try discriminate;intros E;inversion E;reflexivity.
Qed.
Lemma positioned s g:at_host s=Some g->location s=machine_cell g /\route g=machine_cell g.
Proof. destruct s;cbn [at_host];try discriminate;try (destruct t);intro E;inversion E;split;reflexivity. Qed.
Inductive path:chip->nat->nat->chip->Prop:=same c:path c 0 0 c|
 step c t z d v w:observe c=None->advance c=(t,w)->path t d v z->path c(S d)(w+v)z.
Lemma follow c d v t:path c d v t->forall e a z,path t e a z->path c(d+e)(v+a)z.
Proof. induction 1;intros;cbn;auto;rewrite <-Nat.add_assoc;eapply step;eauto. Qed.
Lemma firing x n y:RAMScalarRules.path x n y->path(route x)n n(route y).
Proof.
 induction 1;[constructor|];destruct g;try discriminate;cbn [route];eapply step with(w:=1);[reflexivity|cbn [advance];rewrite H;reflexivity|exact IHpath].
Qed.
Lemma once c t v:observe c=None->advance c=(t,v)->path c 1 v t.
Proof. intros L T;replace v with (v+0) at 1 by lia;eapply step with (w:=v);[exact L|exact T|constructor]. Qed.
Lemma resolved_here s t d v:resolved s d v t->path(location s)d v(location t).
Proof.
 intros R;inversion R;subst.
 - destruct t0;try(exfalso;eapply H;reflexivity);apply once;try reflexivity.
   all:match type of H0 with NetControl.tick ?src=_=>change((let '(new,cost):=NetControl.tick src in (attach(active k)(carry k)new,cost))=(attach(active k)(carry k)q,v));now rewrite H0 end.
 - destruct(positioned _ _ H)as [L Rg];pose proof(firing _ _ _ H0)as T;rewrite (project_route _ _ H1),Rg,<-L in T;exact T.
Qed.
Lemma executed s t d v:execution s d v t->path(location s)d v(location t).
Proof. induction 1;[constructor|eapply follow;[apply resolved_here;exact H|exact IHexecution]]. Qed.
Lemma as_external c d v t:path c d v t->forall x,observe t=Some x->external_path physical_machine c d v x.
Proof. induction 1;intros;[apply external_done;assumption|eapply external_step;eauto]. Qed.
Lemma enters op a b:exists n,path(admitted op(operand op a b))n n(location(boot op(operand op a b))) /\ n<=1.
Proof.
 assert(Goal:exists n g,RAMScalarRules.path(entry op(operand op a b))n g /\n<=1 /\project(boot op(operand op a b))=Some g).
 { destruct op;try (apply start_exact,word_head);RAMScalarRules.reductions. }
 destruct Goal as [n [g [R [N P]]]];exists n;split;[|exact N];rewrite <- (project_route _ _ P);pose proof(firing _ _ _ R)as F;destruct op;exact F.
Qed.
Theorem run op a b:exists d v,external_path physical_machine (PRAMGeneratorMachine.start physical_machine op(operand op a b))d v(RAMScalarCorrect.output op a b)
 /\d<=1+3*price op a b /\v<=1+3*price op a b.
Proof.
 destruct(enters op a b)as [n [Init N]];destruct(physical op a b)as [d [v [Go [D V]]]];
 pose proof(follow _ _ _ _ Init _ _ _ (executed _ _ _ _ Go))as T;exists(n+d),(n+v);split;[eapply as_external;[exact T|reflexivity]|lia].
Qed.
