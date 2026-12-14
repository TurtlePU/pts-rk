From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetControl NetCircuit NetBatch PRAMStencil PRAMStencilScript
 PRAMGeneratorMachine PRAMWireControl PRAMStaticSites PRAMGeneratorRules PRAMScriptCost PRAMScriptAssembly PRAMWireGrade PRAMUniformStencil
 RAMScalarKernel RAMStencilGrade.
Import ListNotations.

Record redex:=Redex {symbol:entry;principal:tree;auxiliary:list tree;tail:list frame}.
Definition fetch {e}(s:PRAMWireControl.state e):option redex:=let '(h,k):=s in match h with
 |returned x=>match k with
  |after p::r=>Some(Redex(return_after p)Nil [x]r)
  |right_operand p y::r=>Some(Redex(return_right p)Nil [x;y]r)
  |left_value y::r=>Some(Redex return_left Nil [x;y]r)
  |substitute y::r=>Some(Redex return_value x [y]r)
  |restore_join b y::r=>Some(Redex return_join x [b;y]r)
  |next_iteration p clock::r=>Some(Redex(return_again p)Nil [x;clock]r)|_=>None end
 |PRAMWireControl.call p x=>match p with
  |both _ _|PRAMGeneratorMachine.append|choice _ _|iterate _=>Some(Redex(beginning p)x []k)
  |_=>Some(Redex(beginning p)Nil [x]k) end
 |PRAMWireControl.lookup i x=>Some(Redex(seeking i)x []k)
 |collect x y back=>Some(Redex collecting x [y;back]k)
 |rebuild back y=>Some(Redex restoring back [y]k)|test p q x y=>Some(Redex(choosing p q)x [y]k)
 |again p x y=>Some(Redex(iterating p)x [y]k)|_=>None end.
Definition plug_frame env b:=match b with after p=>after p
 |right_operand p x=>right_operand p (plug env x)|left_value x=>left_value(plug env x)
 |substitute x=>substitute(plug env x)|restore_join x y=>restore_join(plug env x)(plug env y)
 |next_iteration p x=>next_iteration p (plug env x) end.
Definition output_head (e:engine) o args:option(head e):=match o,args with
 |PRAMGeneratorRules.answer,[x]=>Some(returned x)|invoke p,[x]=>Some(call p x)
 |native_job c,[x]=>Some(circuit(Begin c x))|scalar_job op,[x]=>Some(scalar(start e op x))
 |PRAMGeneratorRules.lookup i,[x]=>Some(PRAMWireControl.lookup i x)|gather_output,[x;y;b]=>Some(collect x y b)
 |restore_output,[b;y]=>Some(rebuild b y)|choice_output p q,[x;y]=>Some(test p q x y)
 |loop_output p,[x;y]=>Some(again p x y)|_,_=>None end.
Definition run_rule e r:option(PRAMWireControl.state e):=match NetWords.inspect(principal r)with
 |None=>None|Some(h,children)=>match rule(symbol r)h with None=>None|Some(o,args,new)=>
  let env:=children++auxiliary r in
  option_map(fun h=>(h,map(plug_frame env)new++tail r))(output_head e o (map(plug env)args)) end end.
Definition physical {e} (s:PRAMWireControl.state e):=match fetch s with Some r=>run_rule e r|_=>None end.
Definition installed_at {e} (s:PRAMWireControl.state e):=match fetch s with Some r=>installed(symbol r)|None=>True end.
Definition delegated {e} (s:PRAMWireControl.state e):=match fst s with circuit _|scalar _=>True|_=>False end.
Definition lost {e} (s:PRAMWireControl.state e):=match fst s with collect(Wire _) _ _|test _ _ (Wire _) _=>True|_=>False end.
Lemma selected_ports e (s:PRAMWireControl.state e) r:fetch s=Some r->length(auxiliary r)=inputs(symbol r).
Proof.
 destruct s as [h k];destruct h;cbn [fetch];try discriminate;
 repeat match goal with |-context [match ?x with _=>_ end]=>destruct x end;intros E;inversion E;reflexivity.
Qed.
Lemma host_step e (s:PRAMWireControl.state e):installed_at s->~delegated s->~lost s->forall t w,
 fire s=(t,w)->(w=0 /\t=s)\/(w=1 /\physical s=Some t).
Proof.
 destruct s as [h k];destruct h as [x|p x|m|u|i x|x y b|b y|p q x y|p x y];cbn [delegated lost fst];intros Closed Native Visible t w T;try contradiction.
 - destruct k as [|r k];[inversion T;auto|];destruct r;destruct x;cbn [fire] in T;inversion T;subst;auto;right;split;reflexivity.
 - destruct p;try destruct x;cbn [fire] in T;inversion T;subst;try solve[left;auto|right;split;reflexivity].
   all: cbn [physical fetch run_rule output_head plug_frame rule plug map fst snd principal symbol tail auxiliary NetWords.inspect List.app nth option_map];
        rewrite value_plug by exact Closed;auto.
 - destruct x;destruct i;cbn [fire] in T;inversion T;subst;try solve[left;auto|right;split;reflexivity].
 - destruct x;try contradiction;inversion T;subst;right;split;reflexivity.
 - destruct b;inversion T;subst;try solve[left;auto|right;split;reflexivity].
 - destruct x;try contradiction;inversion T;subst;right;split;reflexivity.
 - destruct x;try destruct b;inversion T;subst;try solve[left;auto|right;split;reflexivity].
Qed.
Definition finish {e} z:PRAMWireControl.state e:=(returned z,[]).
Lemma trapped e (s:PRAMWireControl.state e) z d v:fire s=(s,0)->s<>finish z->~trace s d v (finish z).
Proof.
 intros Tick Diff T;remember(finish z)as target;induction T;subst;[contradiction|rewrite Tick in H;injection H as <- <-;eapply IHT;auto].
Qed.
Lemma progresses e (s t:PRAMWireControl.state e) w z d v:s<>finish z->fire s=(t,w)->trace s d v (finish z)->
 exists a b,trace t a b (finish z).
Proof. intros D E T;inversion T;subst;[contradiction|];rewrite E in H;inversion H;subst;eauto. Qed.
Lemma successor e (s:PRAMWireControl.state e) z d v:trace s d v (finish z)->s<>finish z->
 exists a b,trace(fst(fire s)) a b (finish z).
Proof. intros T D;destruct(fire s)as [t w]eqn:E;exact(progresses _ _ _ _ _ _ _ D E T). Qed.
Lemma no_discard_wire e i k z d v:~ @trace e (PRAMWireControl.discard(Wire i),k)d v (finish z).
Proof.
 intro T;destruct(successor _ _ _ _ _ T ltac:(discriminate))as [a [b R]];
 eapply trapped;[| |exact R];[reflexivity|discriminate].
Qed.
Lemma visible_run e (s:PRAMWireControl.state e) z d v:trace s d v (finish z)->~lost s.
Proof.
 intros T Lost;destruct s as [h k];destruct h;cbn [lost fst] in Lost;try contradiction.
 all:match goal with H:match ?x with _=>_ end|-_=>destruct x;try contradiction end;
     destruct(successor _ _ _ _ _ T ltac:(discriminate)) as [a [b H]];eapply no_discard_wire;exact H.
Qed.

Fixpoint sealed p:Prop:=match p with literal t=>copyable t|compose a b|both a b|choice a b=>sealed a /\sealed b
 |iterate p=>sealed p|_=>True end.
Lemma sealed_sites p:sealed p->Forall sealed(sites p).
Proof.
 induction p;intros C;cbn [sites];constructor;try exact C.
 all:try solve[constructor|apply Forall_app;unfold sealed in C at 1;intuition|apply IHp,C].
 apply Forall_map,Forall_forall;intros;exact I.
Qed.
Lemma arithmetic_sealed s:sealed(arithmetic s).
Proof. induction s;cbn [arithmetic PRAMStencilScript.combine coordinate fork left right sealed];intuition auto using number_copy. Qed.
Lemma emitter_sealed q:concrete q=true->sealed(emit q).
Proof.
 induction q;intro C;cbn [concrete] in C;cbn [emit repeat_step next_index seed_state seed_clock scoped index saved output
 fork keep left right coordinate sealed].
 all: repeat rewrite andb_true_iff in C;intuition auto using arithmetic_sealed,number_copy.
 apply tree_ok_iff,C.
Qed.

Definition entry_site root c:=match c with beginning p|iterating p|return_after p|return_right p|return_again p=>known root p
 |seeking i=>known root(select i)|choosing p q=>known root p /\ known root q|_=>True end.
Definition frame_site root f:=match f with after p|right_operand p _|next_iteration p _=>known root p|_=>True end.
Definition here_site {e} root (s:PRAMWireControl.state e):=match fetch s with Some r=>entry_site root(symbol r)|None=>True end.
Lemma focus_site e root (m:PRAMGeneratorMachine.machine e):in_control root m->forall k,Forall(frame_site root)k->here_site root(focus m k).
Proof.
 induction m;intros C k K;cbn [in_control] in C.
 1: { destruct k as [|fr k];[exact I|];apply Forall_inv in K;destruct fr;exact K. }
 1: { destruct p;exact C. }
 1:exact I. 1:exact I.
 all: cbn [focus];try solve[apply IHm;[tauto|constructor;[cbn;tauto|exact K]]|exact C|exact I].

Qed.
Lemma fixed_site root c:sealed root->entry_site root c->installed c /\static_size c<=largest_literal root.
Proof.
 destruct c;cbn [entry_site];try destruct p;try solve[split;[exact I|cbn;lia]].
 intros R Site;split;[pose proof(sealed_sites _ R)as H;rewrite Forall_forall in H;exact(H _ Site)|apply bounded_literal,Site].
Qed.
Lemma no_finished_focus e (m:PRAMGeneratorMachine.machine e):forall k z,focus m k=finish z->m=done z /\k=[].
Proof.
 induction m;intros k z E;cbn [focus] in E;try discriminate;try solve[inversion E;auto].
 all: match type of E with focus ?m ?stk=finish ?z=>destruct(IHm stk z E)as [_ Bad];discriminate end.
Qed.
Section Run.
Context {e:engine} (root:script).
Inductive contraction:PRAMWireControl.state e->nat->PRAMWireControl.state e->Prop:=
| local s r t:fetch s=Some r->entry_site root(symbol r)->installed(symbol r)->static_size(symbol r)<=largest_literal root->
 run_rule e r=Some t->contraction s 1 t
| external_step s t w:delegated s->fire s=(t,w)->contraction s w t.
Inductive sweep:PRAMWireControl.state e->nat->nat->PRAMWireControl.state e->Prop:=
| stop s:sweep s 0 0 s
| move s t z w d v:contraction s w t->sweep t d v z->sweep s (S d)(w+v)z.
Lemma follow x d v z:PRAMGeneratorMachine.path x d v(done z)->sealed root->in_control root x->
 sweep(focus x [])d v(finish z).
Proof.
 intro Run;remember(done z)as final.
 induction Run as [x|x y d v w final Live Tick Rest IH];intros Closed Control;[subst;constructor|].
 subst final;assert (Next:fire(focus x [])=(focus y [],w))by(rewrite(simulation x Live),Tick;reflexivity).
 assert (Who:here_site root(focus x []))by(apply focus_site;auto).
 assert (Full:trace (focus x []) (S d)(w+v)(finish z))by(eapply contract;[exact Next|exact(execution _ _ _ _ Rest)]).
 eapply move;[|apply IH;[reflexivity|exact Closed|];pose proof(preserved root x Control);rewrite Tick in H;exact H].
 destruct(focus x [])as [h k]eqn:State.
 assert(Alive:(h,k)<>finish z).
 { intro Done;rewrite <-State in Done;destruct(no_finished_focus _ _ _ _ Done)as [-> _];contradiction. }
 destruct h as [t|p t|m|u|i t|a b c|a b|p q t v'|p clock value];try solve[apply external_step;[exact I|exact Next]].
 all: match type of Next with fire ?s=_=>
  assert(Copy:installed_at s)by(unfold installed_at;unfold here_site in Who;destruct(fetch s);[apply(fixed_site _ _ Closed Who)|exact I]);
  destruct(host_step _ s Copy ltac:(intro Bad;exact Bad) (visible_run _ _ _ _ _ Full) _ _ Next) as [[W Same]|[W Physical]];
  [subst w;rewrite Same in Next;exfalso;eapply trapped;[exact Next|exact Alive|exact Full]|];
  subst w;unfold physical in Physical;unfold here_site in Who;destruct(fetch s)as [r|]eqn:F;try discriminate;
  destruct(fixed_site _ _ Closed Who)as [Ins Bound];eapply local;[exact F|exact Who|exact Ins|exact Bound|exact Physical] end.
Qed.
End Run.
Theorem source_generator flags q:linear q=true->concrete q=true->graded flags q=true->
 exists B,polynomial B /\forall K f,length f<=length flags->RAMStencilGrade.fields flags K f->
 exists d v,@sweep RAMScalarKernel.machine (emit q)(call(emit q)(environment f []),[])d v(finish(build q f [])) /\d<=B K /\v<=B K.
Proof.
 intros L C G;destruct(generated flags q L C G)as [B [P Ready]];exists B;split;[exact P|].
 intros K f N F;destruct(Ready K f N F)as [d [v [Go Price]]];exists d,v;split;[|exact Price];
 apply(follow _ _ _ _ _ Go (emitter_sealed q C)),site_root.
Qed.
