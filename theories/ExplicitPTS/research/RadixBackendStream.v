From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RecordCodec NetWords NetBits NetAdd NetFrontRates PRAMPortData RAMPortGraph RAMPortTrace
 RAMPortInjection RAMPortGraft RAMPortFusion PRAMPortSignature NetNativeRules NetPortNative NetFrontPorts.
From PTSrk.ExplicitPTS.research Require RadixBackendIndexed RadixFront RadixBackendWire.
Import ListNotations.
Set Implicit Arguments.
Set Universe Polymorphism.
Module I:=RadixBackendIndexed. Module X:=I.X. Module B:=I.B. Module T:=I.T. Module S:=I.S. Module F:=S.F. Module R:=I.R. Module Rows:=I.Rows.
Module W:=RadixBackendWire.
Inductive host:Set:=Core(s:I.label)|Word(s:NetWords.control)|Reader(s:NetBits.state)|Failure|Start(tree:bool).
Definition scope(s:S.label):=I.escope s.
Definition native_ready:=scope(S.Old(F.orig R.Ready)).
Definition data h:=Core(I.hd h).
Definition head_at s:=match s with I.Old(X.Old(B.Old(T.Old y)))=>S.read_head y|_=>None end.
Definition ready_at s:=match s with I.Old(X.Old(B.Old(T.Old y)))=>S.split_ready y|_=>false end.
Definition gates mode:= [scope(S.Old(F.orig R.Check));scope(S.nrow Rows.Next);scope(S.Old(F.New(F.Open(S.root_kind mode))));scope(S.New S.Open);
 I.Old(X.Old(B.Old(T.New T.Open)));I.Old(X.Old(B.New(B.Open mode)));I.Old(X.New X.Open);I.New I.Open].
Definition push {L A:Set}(tags:list L)(o:term L A):=fold_right(fun tag k=>node tag[k])o tags.
Definition lit {A:Set} t:=@datum I.label I.hd A (fun _=>node(I.hd E)[])t.
Lemma rehome {A D:Set} t(f:A->term I.label D):sub_term f(rename I.Old(@X.source A t))=lit t.
Proof. unfold X.source,lit;induction t;cbn [datum rename sub_term map];rewrite ?IHt,?IHt1,?IHt2,?IHt3;reflexivity. Qed.
Lemma installed {A:Set} mode t(o:term I.label A):I.bank mode t o=equation(node native_ready[lit t])(push(gates mode)o).
Proof. unfold I.bank,X.bank,B.bank,T.bank,S.bank;cbn[graft place rename sub_graph sub_term map];
 rewrite T.source_sub,B.rehome_source,X.bank_sub,rehome;reflexivity. Qed.
Definition positive s:=match s with Core k=>I.pos k|Failure=>true|_=>false end.
Definition arity s:=match s with Core k=>I.aux k|Word k=>S (NetWords.aux k)|Reader k=>S(NetBits.argc k)|Failure=>0|Start _=>1 end.
Definition launcher {A:Set} mode(t o:term host A):=equation(node(Core native_ready)[t])(push(map Core(gates mode))o).
Definition rules c p n:=match n,p with
 |Core y,Core x=>option_map(place Core)(I.table x y)
 |Word k,Core x=>match head_at x with Some h=>wrow data Word (Core native_ready)h k|_=>None end
 |Reader k,Core x=>match head_at x with Some h=>brow data Word Reader (Core native_ready)Failure c h k|_=>None end
 |Start k,Core x=>if ready_at x then Some(launcher k (var 0)(var 1))else None
 |Start _,Failure=>Some(equation(node(data E)[])(var 0))
 |_,_=>None end.
Definition input c mode bs:=RadixFront.input data Word Reader (Core native_ready) Failure (Start mode)c bs.
Definition result mode ws(g:graph host unit):=exists u,g=place Core u /\I.outcome mode ws(var tt)u.
Lemma renamed t:NetWords.wires t=[]->@rename _ _ Core unit(lit t)=RadixFront.literal data t.
Proof. unfold lit,RadixFront.literal;induction t;intro Is;cbn [NetWords.wires] in Is;try discriminate;
 repeat match goal with H:_++_=[]|-_=>apply app_eq_nil in H as[? ?]end;cbn [datum rename map];rewrite ?IHt,?IHt1,?IHt2,?IHt3 by assumption;reflexivity. Qed.
Lemma lift_path {A:Set} c (g h:graph I.label A) d v:W.path I.pos I.table g d v h->RAMPortTrace.path positive(rules c)(place Core g)d v(place Core h).
Proof. intro P;apply W.physical in P;induction P;[constructor|];eapply RAMPortTrace.step;[|exact IHP];eapply(disjoint_round Core I.pos positive I.table(rules c));try exact H;intros;reflexivity. Qed.
Theorem serial_index c mode ws:0<c->Forall(fun x:list bool=>length x=width c(length ws))ws->
 exists g d,RAMPortTrace.path positive(rules c)(input c mode(concat ws))d d g /\result mode ws g /\d<=(3300+750*c)*(length(concat ws)+1).
Proof.
 intros C Width;destruct(serial_bit_bank c ws C Width)as[r[t[Front[Rg[E Bnd]]]]].
 set(q:=length ws)in *;set(w:=width c q)in *;assert(Q:q<2^w).
 { pose proof(ex_bound q)as[_ U];unfold w,width;assert(exponent q<=c*exponent q)by nia;
   eapply Nat.lt_le_trans;[|apply Nat.pow_le_mono_r;[lia|eassumption]];lia. }
 destruct(@I.connected_index unit mode w ws t (var tt) Q Width Rg E)as[g[d[Run[Out Charge]]]];fold q in Charge.
 assert(Good:Forall R.legal_leaf(words t)).
 { rewrite E;apply Forall_app;split;[apply Forall_map,Forall_forall;intros y _;right;eauto|
   apply Forall_forall;intros y H;apply repeat_spec in H;now left]. }
 assert(Launch:RAMPortTrace.path positive(rules c)
  (RadixFront.state data Word Reader (Core native_ready)Failure(Start mode)(Pack(Answer t)))1 1(place Core(I.bank mode t(var tt)))).
 { rewrite installed;apply RAMPortTrace.one,firing;unfold RadixFront.state,RadixFront.entry;cbn [bit_frame word_frame body map List.app place rename].
   rewrite renamed by(eapply R.no_wires;eassumption);reflexivity. }
 exists(place Core g),(r+(1+d));split.
 - eapply RAMPortTrace.link;[|eapply RAMPortTrace.link;[exact Launch|now apply lift_path]].
   exact(@RadixFront.prefix_path host data Word Reader (Core native_ready)Failure(Start mode)positive(rules c)c arity eq_refl eq_refl
    (fun _=>eq_refl)(fun _=>eq_refl)(fun _=>eq_refl)(fun _ _=>eq_refl)(fun _ _=>eq_refl) _ _ _ Front).
 - split;[exists g;auto|];pose proof(length_uniform _ ws Width)as Len;fold q w in Len.
   assert(Wpos:0<w)by(unfold w,width;pose proof(exponent_pos q);nia).
   set(n:=length(concat ws))in *;destruct q as[|q0]eqn:N.
   + assert(w=c)by(unfold w,width,exponent;change(c*1=c);lia);clear -Charge Len Bnd H;cbn[Nat.mul]in Len;subst n;nia.
   + assert(SQ:S q0<=n)by nia;assert(SW:w<=n)by nia;clear -Charge Len Bnd SQ SW;nia.
Qed.
Lemma known_data x h:head_at x=Some h->x=I.hd h.
Proof. destruct x as[[[[x|x]|x]|x]|x];try discriminate;intro A;cbn [head_at] in A;now rewrite(S.known_data x A). Qed.
Lemma known_ready x:ready_at x=true->x=native_ready.
Proof. destruct x as[[[[x|x]|x]|x]|x];try discriminate;intro A;cbn [ready_at] in A;now rewrite(@S.known_ready x A). Qed.
Theorem host_signature c:rules_well_formed positive arity(rules c)(12+c).
Proof.
 intros p n rhs M;destruct n as[y|k|b| |mode],p as[x|kk|bb| |mm];try discriminate.
 - cbn [rules]in M;destruct(I.table x y)as[g|]eqn:R0;try discriminate;inversion M;subst.
   destruct(embedded Core I.pos positive I.aux arity I.table 12 x y g (fun _=>eq_refl)(fun _=>eq_refl)I.signature R0)as[P[N[F0[Q[A L]]]]];repeat split;auto;lia.
 - cbn [rules]in M;destruct(head_at x)as[h|]eqn:H;try discriminate;rewrite(known_data x H).
   destruct(@valid_word host data Word (Core native_ready)Failure arity (fun _=>eq_refl)(fun _=>ltac:(cbn;lia))eq_refl eq_refl h k rhs M)as[W0[Q[A L]]];repeat split;auto;lia.
 - cbn [rules]in M;destruct(head_at x)as[h|]eqn:H;try discriminate;rewrite(known_data x H).
   destruct(@valid_bit host data Word Reader(Core native_ready)Failure arity(fun _=>eq_refl)(fun _=>ltac:(cbn;lia))(fun _=>ltac:(cbn;lia))eq_refl eq_refl c h b rhs M)as[W0[Q[A L]]];repeat split;auto;lia.
 - cbn [rules]in M;destruct(ready_at x)eqn:H;try discriminate;rewrite(@known_ready x H);inversion M;subst;repeat split;try reflexivity;cbn;lia.
 - inversion M;subst;repeat split;try reflexivity;cbn;lia.
Qed.
Definition project x:=match x with Core s=>head_at s|_=>None end.
Theorem impossible_length c mode bs:0<c->(forall q,length bs<>Serial.bits c q)->
 exists d,RAMPortTrace.path positive(rules c)(input c mode bs)d d(RadixFront.result data []) /\
 RadixFront.observe project(RadixFront.result data [])=Some [] /\d<=(31+4*c)*(length bs+2).
Proof. exact(@RadixFront.impossible_length host data Word Reader(Core native_ready)Failure(Start mode)positive(rules c)c arity eq_refl eq_refl
 (fun _=>eq_refl)(fun _=>eq_refl)(fun _=>eq_refl)(fun _ _=>eq_refl)(fun _ _=>eq_refl)eq_refl eq_refl eq_refl project(fun _=>eq_refl)bs). Qed.
Definition labels:=map Core I.labels++[Start false;Start true;Failure]++map Word[Wrap;Restore;Level;Second;Gather;Odd;Twin;Return]++
 map Reader[Boundary;Remaining;Grow;NetBits.Extra;ReadExtra;Width;ReadWidth;DropN;DropR;Discard;More;Group;Marks;ReadGroup;DropMarks].
Theorem finite_host k:In k labels.
Proof. unfold labels;repeat rewrite in_app_iff;destruct k as[s|w|b| |mode];[left;apply in_map,I.finite_signature|right;right;left;apply in_map;destruct w;cbn;tauto|
 right;right;right;apply in_map;destruct b;cbn;tauto|right;left;cbn;tauto|right;left;destruct mode;cbn;tauto]. Qed.
Print Assumptions serial_index.
Print Assumptions impossible_length.
Print Assumptions host_signature.
Print Assumptions finite_host.
