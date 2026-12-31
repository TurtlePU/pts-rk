From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import RAMPortGraph RAMPortAlgebra RAMPortTrace RAMPortFusion RAMPortInjection RAMPortGraft PRAMPortSignature NetNativeRules NetPortNative.
From PTSrk.ExplicitPTS.research Require RadixSliceHost RadixForestPorts RadixCapacity RadixScatterNextOpen.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Inductive data_id:Set:=End|Bit(b:bool)|Bounds|Row|Stop.
Definition row_label x:=match x with End=>RadixSliceRows.K RadixSliceMath.LocalEnd|Bit b=>RadixSliceRows.K(RadixSliceMath.LocalBit b)
 |Bounds=>RadixSliceRows.C RadixSliceRows.Bounds|Row=>RadixSliceRows.C RadixSliceRows.Row|Stop=>RadixSliceRows.C RadixSliceRows.EndRows end.
Definition source x:=RadixSliceHost.Rows(row_label x).
Definition source_view x:=match x with
 |RadixSliceHost.Rows(RadixSliceRows.K RadixSliceMath.LocalEnd)=>Some End|RadixSliceHost.Rows(RadixSliceRows.K(RadixSliceMath.LocalBit b))=>Some(Bit b)
 |RadixSliceHost.Rows(RadixSliceRows.C RadixSliceRows.Bounds)=>Some Bounds|RadixSliceHost.Rows(RadixSliceRows.C RadixSliceRows.Row)=>Some Row
 |RadixSliceHost.Rows(RadixSliceRows.C RadixSliceRows.EndRows)=>Some Stop|_=>None end.
Definition group z:=RadixForestPorts.Bundle(RadixBundleHost.Groups z).
Definition dest x:=group(match x with End=>RadixGroupCollect.K RadixMoveTrie.End|Bit b=>RadixGroupCollect.K(RadixMoveTrie.Bit b)
 |Bounds=>RadixGroupCollect.C RadixGroupCollect.Bounds|Row=>RadixGroupCollect.C RadixGroupCollect.Row|Stop=>RadixGroupCollect.C RadixGroupCollect.Stop end).
Definition dest_view x:=match x with
 |RadixForestPorts.Bundle(RadixBundleHost.Groups(RadixGroupCollect.K RadixMoveTrie.End))=>Some End
 |RadixForestPorts.Bundle(RadixBundleHost.Groups(RadixGroupCollect.K(RadixMoveTrie.Bit b)))=>Some(Bit b)
 |RadixForestPorts.Bundle(RadixBundleHost.Groups(RadixGroupCollect.C RadixGroupCollect.Bounds))=>Some Bounds
 |RadixForestPorts.Bundle(RadixBundleHost.Groups(RadixGroupCollect.C RadixGroupCollect.Row))=>Some Row
 |RadixForestPorts.Bundle(RadixBundleHost.Groups(RadixGroupCollect.C RadixGroupCollect.Stop))=>Some Stop|_=>None end.
Lemma dest_ref z:dest_view(dest z)=Some z. Proof. destruct z;reflexivity. Qed.
Lemma dest_exact x z:dest_view x=Some z->dest z=x.
Proof. destruct x as[[[x|x]|x|x]|x];try discriminate;destruct x;try discriminate;intro E;now injection E as <-. Qed.
Lemma source_ref z:source_view(source z)=Some z. Proof. destruct z;reflexivity. Qed.
Lemma source_exact x z:source_view x=Some z->source z=x.
Proof. destruct x as[x|[x|x]|x];try discriminate;destruct x;try discriminate;intro E;now injection E as <-. Qed.
Inductive cmd:Set:=First|CapSet|FirstWord|CapWord|LengthWord|Convert(zero:bool)|Back(b zero:bool)|Single|Twins|Pack|At|From|Packed|Prepend|Go|Park.
Inductive label:Set:=Old(k:RadixSliceHost.label)|Forest(k:RadixForestPorts.label)|Cap(k:RadixCapacity.label)|C(cmd:cmd).
Definition inst s:=match dest_view s with Some z=>Old(source z)|None=>Forest s end.
Definition read s:=match s with Old x=>option_map dest(source_view x)|Forest x=>match dest_view x with None=>Some x|_=>None end|_=>None end.
Lemma reflect s:read(inst s)=Some s.
Proof. unfold inst;destruct(dest_view s)as[z|]eqn:E;[cbn[read];rewrite source_ref;change(Some(dest z)=Some s);now rewrite(dest_exact _ E)|cbn[read];now rewrite E]. Qed.
Lemma exact_label s x:read s=Some x->inst x=s.
Proof. destruct s as[s|s|s|s];try discriminate.
 - unfold read;destruct(source_view s)as[z|]eqn:E;try discriminate;intro H;injection H as <-;unfold inst;now rewrite dest_ref,(source_exact _ E).
 - unfold read;destruct(dest_view s)eqn:E;try discriminate;intro H;injection H as <-;unfold inst;now rewrite E. Qed.
Definition power p:=match p with RadixCapacity.End=>Old(source End)|RadixCapacity.Bit b=>Old(source(Bit b))|_=>Cap p end.
Definition cap_view p:=match p with Old x=>match source_view x with Some End=>Some RadixCapacity.End|Some(Bit b)=>Some(RadixCapacity.Bit b)|_=>None end
 |Cap x=>match x with RadixCapacity.End|RadixCapacity.Bit _=>None|_=>Some x end|_=>None end.
Lemma power_ref p:cap_view(power p)=Some p. Proof. destruct p;reflexivity. Qed.
Lemma power_exact p x:cap_view p=Some x->power x=p.
Proof. destruct p as[p|p|p|p];try discriminate.
 - unfold cap_view;destruct(source_view p)as[z|]eqn:E;try discriminate;destruct z;try discriminate;intro F;injection F as <-;unfold power;now rewrite(source_exact _ E).
 - destruct p;try discriminate;intro E;now injection E as <-. Qed.
Definition pos k:=match k with Old s=>RadixSliceHost.pos s|Forest s=>RadixForestPorts.pos s|Cap s=>RadixCapacity.pos s|C Single|C Twins|C Packed=>true|_=>false end.
Definition aux k:=match k with Old s=>RadixSliceHost.aux s|Forest s=>RadixForestPorts.aux s|Cap s=>RadixCapacity.aux s
 |C First=>6|C CapSet=>8|C FirstWord|C CapWord|C LengthWord=>9|C(Convert _)|C(Back _ _)|C Single|C Pack|C Packed=>1|C Twins=>2
 |C At|C From|C Prepend=>4|C Go=>5|C Park=>6 end.
Lemma polarity x:pos(inst x)=RadixForestPorts.pos x.
Proof. destruct x as[[[x|x]|x|x]|x];try reflexivity;destruct x;reflexivity. Qed.
Lemma arity x:aux(inst x)=RadixForestPorts.aux x.
Proof. destruct x as[[[x|x]|x|x]|x];try reflexivity;destruct x;reflexivity. Qed.
Lemma cap_pol x:pos(power x)=RadixCapacity.pos x. Proof. destruct x;reflexivity. Qed.
Lemma cap_aux x:aux(power x)=RadixCapacity.aux x. Proof. destruct x;reflexivity. Qed.
Definition v:=@var label nat.
Definition c {A:Set} s(xs:list(term label A)):=node(C s)xs.
Definition fc {A:Set} s(xs:list(term label A)):=node(inst(RadixForestPorts.C s))xs.
Definition sort {A:Set} s(xs:list(term label A)):=node(inst(RadixForestPorts.Bundle(RadixBundleHost.Pieces(RadixViewPieces.K(RadixViewArithmetic.K s)))))xs.
Definition pc {A:Set} s(xs:list(term label A)):=node(power s)xs.
Definition bridge:=equation(v 1)(c First[v 0;v 2;v 3;v 4;v 5;v 6]).
Definition ext p n:option(graph label nat):=match p,n with RadixSliceHost.Rows(RadixSliceRows.C RadixSliceRows.Finished),RadixSliceHost.C RadixSliceHost.Keep=>Some bridge|_,_=>None end.
Definition rawrow p n:option(graph label nat):=match p,n with
 |RadixSliceHost.Rows(RadixSliceRows.C RadixSliceRows.Open),First=>Some(equation(v 0)(pc(RadixCapacity.Scan true)[c CapSet[v 1;v 2;v 3;v 4;v 5;v 6;v 7;v 8]]))
 |RadixSliceHost.Rows(RadixSliceRows.K RadixSliceMath.LocalEnd),Convert false=>Some(equation(c Single[sort RadixPorts.EndKey[]])(v 0))
 |RadixSliceHost.Rows(RadixSliceRows.K RadixSliceMath.LocalEnd),Convert true=>Some(equation(c Twins[sort RadixPorts.EndKey[];sort RadixPorts.EndKey[]])(v 0))
 |RadixSliceHost.Rows(RadixSliceRows.K(RadixSliceMath.LocalBit b)),Convert z=>Some(equation(v 0)(c(Convert z)[c(Back b z)[v 1]]))
 |RadixSliceHost.Rows(RadixSliceRows.C RadixSliceRows.Empty),Pack=>Some(equation(c Packed[fc RadixForestPorts.Empty[]])(v 0))
 |RadixSliceHost.Rows(RadixSliceRows.C RadixSliceRows.Owners),Pack=>Some(equation(v 0)(c(Convert false)[c At[v 1;v 2;v 3;v 4]]))
 |_,_=>None end.
Definition caprow p n:option(graph label nat):=match p,n with RadixCapacity.Result _ false,CapSet=>
 Some(equation(v 0)(c(Convert false)[c FirstWord[v 1;v 2;v 3;v 4;v 5;v 6;v 7;v 8;v 9]]))|_,_=>None end.
Definition own p n:option(graph label nat):=match p,n with
 |Single,Back b false=>Some(equation(c Single[sort(RadixPorts.Digit b)[v 0]])(v 1))
 |Twins,Back b true=>Some(equation(c Twins[sort(RadixPorts.Digit b)[v 0];sort(RadixPorts.Digit false)[v 1]])(v 2))
 |Single,FirstWord=>Some(equation(v 1)(c(Convert false)[c CapWord[v 0;v 2;v 3;v 4;v 5;v 6;v 7;v 8;v 9]]))
 |Single,CapWord=>Some(equation(v 2)(c(Convert true)[c LengthWord[v 1;v 0;v 3;v 4;v 5;v 6;v 7;v 8;v 9]]))
 |Twins,LengthWord=>Some(equation(v 6)(c Pack[c Go[v 2;v 0;v 1;v 3;c Park[v 5;v 4;v 7;v 8;v 9;v 10]]]))
 |Single,At=>Some(equation(v 1)(c(Convert false)[c From[v 0;v 2;v 3;v 4]]))
 |Single,From=>Some(equation(v 3)(c Pack[c Prepend[v 1;v 0;v 2;v 4]]))
 |Packed,Prepend=>Some(equation(c Packed[fc RadixForestPorts.Owners[v 1;v 2;v 3;v 0]])(v 4))
 |Packed,Go=>Some(equation(v 0)(fc RadixForestPorts.Walk[v 1;v 2;v 3;v 4;sort RadixPorts.EndKey[];fc RadixForestPorts.Empty[];v 5]))
 |_,_=>None end.
Definition table(p n:label):option(graph label nat):=match n with
 |Old y=>match p with Old x=>match RadixSliceHost.table x y with Some g=>Some(place Old g)|None=>ext x y end|_=>None end
 |Forest y=>match dest_view y,read p with None,Some x=>option_map(place inst)(RadixForestPorts.table x y)|_,_=>None end
 |Cap y=>match y,cap_view p with RadixCapacity.Scan _,Some x|RadixCapacity.Back _ _,Some x=>option_map(place power)(RadixCapacity.table x y)|_,_=>None end
 |C y=>match p with Old x=>rawrow x y|Cap x=>caprow x y|C x=>own x y|_=>None end end.
Lemma front_hit p n g:RadixSliceHost.table p n=Some g->table(Old p)(Old n)=Some(place Old g).
Proof. intro E;unfold table;now rewrite E. Qed.
Lemma fold_hit p n g:RadixForestPorts.table p n=Some g->table(inst p)(inst n)=Some(place inst g).
Proof. intro E;assert(N:dest_view n=None).
 { destruct(dest_view n)as[z|]eqn:F;auto;pose proof(@RadixForestPorts.signature p n g E)as[_[Neg _]];rewrite <-(dest_exact _ F)in Neg;destruct z;discriminate. }
 unfold inst at 2;rewrite N;cbn[table];rewrite N,reflect,E;reflexivity. Qed.
Lemma cap_hit p n g:RadixCapacity.table p n=Some g->table(power p)(power n)=Some(place power g).
Proof. intro E;pose proof(@RadixCapacity.signature p n g E)as[_[Neg _]];destruct n;try discriminate;cbn[power table];rewrite power_ref,E;reflexivity. Qed.
Definition checked p n (z:option(graph label nat)):=match z with None=>true|Some h=>
 pos p &&negb(pos n)&&conserved(free_names h)(seq 0(aux p+aux n))&&bound_ok h&&graph_arity aux h&&(size h<=?12)end.
Definition valid p n h:=pos p=true /\pos n=false /\Permutation.Permutation(free_names h)(seq 0(aux p+aux n)) /\bound_linear h /\graph_arity aux h=true /\size h<=12.
Lemma validated p n z h:checked p n z=true->z=Some h->valid p n h.
Proof. intros H ->;unfold checked in H;rewrite !andb_true_iff,negb_true_iff,Nat.leb_le in H;
 destruct H as[[[[[L M] V] B] A] Z];repeat split;auto using conservation,internal_ok. Qed.
Lemma ext_valid p n h:ext p n=Some h->valid(Old p)(Old n)h.
Proof. destruct p as[p|[p|p]|p],n as[n|n|n];try discriminate;destruct p,n;try discriminate;intro E;injection E as <-;apply(@validated _ _ (Some bridge) _);reflexivity. Qed.
Lemma raw_checked p n:checked(Old p)(C n)(rawrow p n)=true.
Proof. destruct p as[p|[p|p]|p];try reflexivity;destruct p,n;try reflexivity;repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Lemma cap_checked p n:checked(Cap p)(C n)(caprow p n)=true.
Proof. destruct p,n;try reflexivity;repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Lemma own_checked p n:checked(C p)(C n)(own p n)=true.
Proof. destruct p,n;try reflexivity;repeat match goal with b:bool|-_=>destruct b end;reflexivity. Qed.
Theorem signature:rules_well_formed pos aux table 12.
Proof. intros p n h E;destruct n as[n|n|n|n].
 - destruct p as[p|p|p|p];try discriminate;unfold table in E;destruct(RadixSliceHost.table p n)as[z|]eqn:F;
   [injection E as <-;exact(@embedded _ _ Old RadixSliceHost.pos pos RadixSliceHost.aux aux RadixSliceHost.table 12 p n z(fun _=>eq_refl)(fun _=>eq_refl)RadixSliceHost.signature F)|apply ext_valid,E].
 - unfold table in E;destruct(dest_view n)eqn:N;try discriminate;destruct(read p)as[x|]eqn:P;try discriminate;
   destruct(RadixForestPorts.table x n)as[z|]eqn:F;try discriminate;injection E as <-;rewrite <-(exact_label _ P).
   assert(Y:inst n=Forest n)by(unfold inst;rewrite N;reflexivity);rewrite <-Y;
   exact(@embedded _ _ inst RadixForestPorts.pos pos RadixForestPorts.aux aux RadixForestPorts.table 12 x n z polarity arity RadixForestPorts.signature F).
 - unfold table in E;destruct n;try discriminate;destruct(cap_view p)as[x|]eqn:P;try discriminate;
   match type of E with option_map _ (RadixCapacity.table _ ?n)=_ =>destruct(RadixCapacity.table x n)as[z|]eqn:F;try discriminate;injection E as <-;
   rewrite <-(power_exact _ P);change(Cap n)with(power n);destruct(@embedded _ _ power RadixCapacity.pos pos RadixCapacity.aux aux RadixCapacity.table 6 x n z cap_pol cap_aux RadixCapacity.signature F)as[L[R[T[B[A M]]]]];repeat split;try assumption;lia end.
 - destruct p as[p|p|p|p];try discriminate;[exact(@validated _ _ _ _ (raw_checked p n)E)|exact(@validated _ _ _ _ (cap_checked p n)E)|exact(@validated _ _ _ _ (own_checked p n)E)].
Qed.
Lemma transfer {S A B:Set}(j:S->label)(f:A->term label B)(a:S->bool)(t:S->S->option(graph@{Set Set Set Set} S nat)):
 (forall s,pos(j s)=a s)->(forall p n g,t p n=Some g->table(j p)(j n)=Some(place j g))->
 forall g d v h,RadixBackendWire.path a t g d v h->RadixBackendWire.path pos table(graft j f g)d v(graft j f h).
Proof. intros Pol Hit g d v h Run;induction Run;[constructor|];eapply RadixBackendWire.step;[|exact IHRun];destruct H;apply RadixBackendWire.firing;
 exact(@RadixScatterNextOpen.graft_hit _ _ j a pos t table Pol Hit A B f _ _ _ H). Qed.
Print Assumptions signature.
