From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetControl NetCircuit NetGates PRAMStencil PRAMStencilScript
 PRAMGeneratorMachine PRAMGeneratorRules PRAMWireControl PRAMStaticSites PRAMWireGrade PRAMGeneratorRates RAMScalarRules RAMScalarEngine RAMStencilGrade
 RAMGeneratorBridge RAMGeneratorPhysical NetNativeRules NetNativeLocal PRAMCircuitLocal NetPhysicalCircuit.
Import ListNotations.
Definition chip_shape c:=match c with backend _ _ (Done _)=>false|backend _ _ t=>typed t|_=>true end.
Lemma attach_shape r regs t:typed t=true->chip_shape(attach r regs t)=true.
Proof. destruct t;cbn [chip_shape attach];auto. Qed.
Lemma route_shape g:chip_shape(route g)=true.
Proof. destruct g as [c x xs|o xs];[reflexivity|];destruct o;destruct xs as [|x [|y [|z zs]]];try reflexivity;
 apply attach_shape;destruct p;reflexivity. Qed.
Definition shape(s:PRAMWireControl.state physical_machine):=match fst s with circuit m=>shaped m|scalar u=>chip_shape u|_=>true end.
Lemma leaving o args k h:output_head physical_machine o args=Some h->shape(h,k)=true.
Proof. destruct o;destruct args as [|x [|y [|b [|z zs]]]];cbn [output_head];intro P;inversion P;reflexivity. Qed.
Lemma transitioned r s:run_rule physical_machine r=Some s->shape s=true.
Proof.
 unfold run_rule;destruct(NetWords.inspect(principal r))as [[h ch]|];try discriminate;destruct(PRAMGeneratorRules.rule(symbol r)h)as [[[o args] frames]|];try discriminate;
 destruct(output_head physical_machine o _)as [v|]eqn:E;intro P;inversion P;subst;apply(leaving _ _ _ _ E).
Qed.
Section Network.
Variable root:script.
Inductive moves:PRAMWireControl.state physical_machine->nat->PRAMWireControl.state physical_machine->Prop:=
| script_row s r t:fetch s=Some r->entry_site root(symbol r)->PRAMGeneratorRules.installed(symbol r)->
 static_size(symbol r)<=largest_literal root->run_rule physical_machine r=Some t->moves s 1 t
| finish_circuit k t:moves(circuit(Return t),k)1(returned t,k)
| circuit_round k m n w:returning m=false->shaped m=true->PRAMCircuitLocal.resolved m n w->pulse m=(n,w)->moves(circuit m,k)w(circuit n,k)
| finish_scalar k t:moves(@scalar physical_machine(finished t),k)1(returned t,k)
| bit_rule k g q:RAMScalarRules.fire g=Some q->moves(@scalar physical_machine(machine_cell g),k)1(@scalar physical_machine(route q),k)
| arithmetic_round k r regs t t' w:typed t=true->NetNativeLocal.parallel t=(t',w)->
 moves(@scalar physical_machine(backend r regs t),k)w(@scalar physical_machine(attach r regs t'),k).
Inductive path:PRAMWireControl.state physical_machine->nat->nat->PRAMWireControl.state physical_machine->Prop:=
|same s:path s 0 0 s|step s t n v w z:moves s w t->path t n v z->path s(S n)(w+v)z.
Lemma phase s w t:contraction root s w t->shape s=true->shape t=true /\(moves s w t \/(s=t /\w=0)).
Proof.
 intros R Q;inversion R as [s0 r t0 F K I B M|s0 t0 w0 D T];subst.
 - split;[apply (transitioned r _ M)|left;eapply script_row;eassumption].
 - destruct s as [h k];destruct h as [v|p x|m|u|i x|x y b|x y|p q x y|p c x];cbn [delegated fst] in D;try contradiction.
   + destruct(answer_or_ready m)as [[x ->]|Alive];[inversion T;subst;split;[reflexivity|left;constructor]|].
     assert(E:PRAMWireControl.fire(circuit m,k)=let '(n,cost):=round m in ((@circuit physical_machine n,k),cost))by(destruct m;try discriminate;reflexivity).
     rewrite E in T;destruct(round m)as [n v]eqn:N;inversion T;subst;change(shaped m=true)in Q.
     pose proof(NetPhysicalCircuit.exact _ Q)as P;rewrite N in P;pose proof(NetPhysicalCircuit.installed _ Q)as O;rewrite P in O.
     pose proof(round_exact m)as A;rewrite N in A;split;[exact O|left;apply circuit_round;assumption].
   + change(chip_shape u=true)in Q;destruct u as [g|r regs j|x|].
     * cbn [PRAMWireControl.fire PRAMGeneratorMachine.answer observe PRAMGeneratorMachine.advance physical_machine RAMScalarEngine.advance] in T.
       destruct(RAMScalarRules.fire g)as [q|]eqn:Fire;inversion T;subst;[split;[apply route_shape|left;now apply bit_rule]|split;[reflexivity|auto]].
     * assert(J:typed j=true)by(destruct j;try discriminate;exact Q);pose proof(functional _ J)as Eq.
       cbn [PRAMWireControl.fire PRAMGeneratorMachine.answer observe PRAMGeneratorMachine.advance physical_machine RAMScalarEngine.advance] in T.
       destruct(NetControl.tick j)as [n v]eqn:N;inversion T;subst.
       pose proof(preserved _ J)as Next;rewrite Eq in Next;split;[apply attach_shape,Next|left;apply arithmetic_round;assumption].
     * inversion T;subst;split;[reflexivity|left;constructor].
     * inversion T;subst;split;[reflexivity|auto].
Qed.
Lemma tightened s n v t:sweep root s n v t->shape s=true->exists d,d<=n /\path s d v t.
Proof.
 induction 1;intro Q;[exists 0;split;constructor|];destruct(phase _ _ _ H Q)as [T E];
 destruct(IHsweep T)as [a [A P]];destruct E as [Run|[-> ->]];
 [exists(S a);split;[lia|eapply step;eassumption]|exists a;split;[lia|exact P]].
Qed.
End Network.
Theorem generated flags q:linear q=true->concrete q=true->graded flags q=true->
 exists B,polynomial B /\forall K f,length f<=length flags->RAMStencilGrade.fields flags K f->
 exists d v,path(emit q)(call(emit q)(environment f []),[])d v(RAMGeneratorBridge.finish(build q f [])) /\d<=B K /\v<=B K.
Proof.
 intros L C G;destruct(RAMGeneratorPhysical.generated flags q L C G)as [B [P R]];exists B;split;[exact P|].
 intros K f N F;destruct(R _ _ N F)as [n [v [Go [D V]]]];
 destruct(tightened _ _ _ _ _ Go eq_refl)as [d [Dd End]];exists d,v;split;[exact End|lia].
Qed.
