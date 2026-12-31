From Stdlib Require Import Arith.PeanoNat List Bool Lia Sorting.Permutation.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetBatch PRAMSourceTape.
Import ListNotations.
Definition packed n xs:=Cell(port_node n)(chain xs).
Definition patch:=(tree*tree)%type.
Definition linear(p:patch):=Permutation(wires(fst p))(wires(snd p))/\NoDup(wires(fst p)).
Definition realizes(p:patch) x y:=exists env,plug env(fst p)=x /\ plug env(snd p)=y.
Lemma port_plug n env:plug env(port_node n)=port_node n.
Proof. induction n;cbn;congruence. Qed.
Lemma chain_plug xs env:plug env(chain xs)=chain(map(plug env)xs).
Proof. induction xs;cbn;congruence. Qed.
Lemma packed_plug n xs env:plug env(packed n xs)=packed n(map(plug env)xs).
Proof. unfold packed;cbn [plug];rewrite port_plug,chain_plug;reflexivity. Qed.
Lemma closed_plug t:copyable t->forall env,plug env t=t.
Proof. induction 1;intro env;cbn;congruence. Qed.
Lemma closed_wires t:copyable t->wires t=[].
Proof. induction 1;cbn;now rewrite ?IHcopyable,?IHcopyable1,?IHcopyable2. Qed.
Lemma wire_packed n xs:wires(packed n xs)=flat_map wires xs.
Proof. unfold packed;cbn [wires];assert(W:wires(port_node n)=[])by(induction n;cbn;auto);rewrite W;cbn [List.app];induction xs;cbn [chain wires flat_map];[reflexivity|now rewrite IHxs]. Qed.
(** Each probe consumes either the root of a fixed constructor or a
    wire. The latter is moved to the control's auxiliary ports unchanged.
    The matched fields form a bounded list determined by its static site. *)
Inductive probe:=hold|test(h:NetWords.head).
Fixpoint probes p:=match p with
 |Wire _=>[hold]|Nil=>[test E]|Blank=>[test B]|NetWords.Bit b x=>test(Digit b)::probes x|Leaf x=>test L::probes x
 |Cell x y=>test C::probes x++probes y|Fork x y=>test F::probes x++probes y
 |LeftFrame x y=>test KL::probes x++probes y|RightFrame x y z=>test KR::probes x++probes y++probes z|LastFrame x=>test KD::probes x end.
Definition heq (x y:NetWords.head):{x=y}+{x<>y}. Proof. decide equality;apply Bool.bool_dec. Defined.
Definition probe_step (p:probe)(todo saved:list tree):option(list tree*list tree):=
 match todo with []=>None|x::xs=>match p with hold=>Some(xs,x::saved)|test h=>match NetWords.inspect x with
 |Some(k,ch)=>if heq h k then Some(ch++xs,saved) else None|None=>None end end end.
Fixpoint walk todo saved code:=match code with []=>Some(todo,saved)|p::ps=>match probe_step p todo saved with Some(t,s)=>walk t s ps|_=>None end end.
Lemma followed p x y t s:walk x y p=Some(t,s)->forall q,walk x y(p++q)=walk t s q.
Proof. revert x y t s;induction p;intros x y t s M q;[cbn in M;inversion M;reflexivity|cbn in *;destruct(probe_step a x y)as [[u v]|];[apply IHp,M|discriminate]]. Qed.
Lemma collect p env:forall tail saved,walk(plug env p::tail)saved(probes p)=Some(tail,rev(map(fun j=>nth j env Nil)(wires p))++saved).
Proof.
 induction p;intros tail saved;cbn [plug probes wires].
 all:try solve[reflexivity].
 all:try destruct b;cbn [walk probe_step NetWords.inspect heq List.app].
 all:repeat match goal with |-context [heq ?x ?x]=>destruct(heq x x);[cbn beta iota|contradiction]end.
 all:repeat match goal with
 |H:forall tail saved,walk(plug _ ?x::tail)saved(probes ?x)=_ |-context[walk _ _ (probes ?x++_)]=>rewrite(followed _ _ _ _ _ (H _ _))
 |H:forall tail saved,walk(plug _ ?x::tail)saved(probes ?x)=_ |-context[walk (plug _ ?x::_) _ (probes ?x)]=>rewrite H end.
 all:rewrite ?map_app,?rev_app_distr,?app_assoc;reflexivity.
Qed.
Lemma inspected_cost p:List.length(probes p)=agents p+List.length(wires p).
Proof. induction p;cbn [probes wires agents List.length];rewrite ?length_app in *;lia. Qed.
