From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetAdd NetControl NetPropagate NetBatch NetGates NetCircuit NetCost NetVector NetTemplate NetCompileTemplate NetNumerals NetFrameTemplate NetStage NetStore NetInput.
From PTSrk.ExplicitPTS Require PRAMScan PRAMState FrameDriver.
Import ListNotations.

Inductive resume:=NextSites (rest:list stencil)(clock:tree)(yes:bool)|Bump(clock:tree)(yes:bool)|Last.
Inductive device:=Prefix(rest:list stencil)(clock:tree)(yes:bool)(data:tree)(stack:list code)
  |Loop(clock:tree)(yes:bool)(data:tree)(stack:list code)|CopyArgs(r:stencil)(s:resume)(t:task)(stack:list code)
  |Generating(s:resume)(data:tree)(a:assembler)(stack:list code)|Resume(s:resume)(data:tree)(stack:list code)
  |Stride2(clock:tree)(yes:bool)(n rest:tree)(stack:list code)|Stride3(clock:tree)(yes:bool)(n last rest:tree)(stack:list code)
  |Dispose(t:task)(stack:list code)|Fold(stack:list code)(tail:code)|Output(p:code).
Definition around p:=Seq accept_words(Seq (grow 0)(Seq(input_file 6)(Seq p (Seq(port_data 5)(Op FirstInput))))).
Definition advance m:device*nat:=match m with
  |Prefix [] clock yes env stack=>(Loop clock yes env stack,1)
  |Prefix(r::rest) clock yes env stack=>(CopyArgs r(NextSites rest clock yes)(Job(Local Dup)env[])stack,1)
  |Loop(Bit _ t) yes env stack=>(CopyArgs scan_site(Bump t yes)(Job(Local Dup)env[])stack,1)
  |Loop Nil yes env stack=>(CopyArgs(final_site yes)Last(Job(Local Dup)env[])stack,1)
  |CopyArgs r s (Done [x;y]) stack=>(Generating s x (Build r y Stop)stack,1)
  |CopyArgs r s t stack=>let '(u,w):=tick t in(CopyArgs r s u stack,w)
  |Generating s env (Ready p Stop)stack=>(Resume s env (p::stack),1)
  |Generating s env a stack=>let '(u,w):=NetTemplate.step a in(Generating s env u stack,w)
  |Resume(NextSites rest clock yes)env stack=>(Prefix rest clock yes env stack,1)
  |Resume(Bump clock yes)(Cell n rest)stack=>(Stride2 clock yes n rest stack,1)
  |Stride2 clock yes n(Cell last rest)stack=>(Stride3 clock yes n last rest stack,1)
  |Stride3 clock yes n last (Cell stride term)stack=>(Loop clock yes (Cell n(Cell last(Cell(Bit false stride)term))) stack,1)
  |Resume Last env stack=>(Dispose (Job(Local Erase)env[]) stack,1)
  |Dispose(Done [])stack=>(Fold stack(Op Identity),1)
  |Dispose t stack=>let '(u,w):=tick t in(Dispose u stack,w)
  |Fold(p::ps)tail=>(Fold ps(Seq p tail),1)|Fold [] tail=>(Output(around tail),1)|_=>(m,0) end.
Inductive ticks:device->nat->nat->device->Prop:=idle a:ticks a 0 0 a|step a b d v c w:advance a=(b,w)->ticks b d v c->ticks a(S d)(w+v)c.
Lemma link_runs a d v b:ticks a d v b->forall e u c,ticks b e u c->ticks a(d+e)(v+u)c.
Proof. induction 1;intros;cbn;auto;rewrite <-Nat.add_assoc;eapply step;eauto. Qed.
Lemma copied r s t d v x y:trace t d v [x;y]->forall stack,ticks(CopyArgs r s t stack)(S d)(S v)(Generating s x(Build r y Stop)stack).
Proof. intros T;remember [x;y] as xs eqn:E in T;induction T as [xs|t b d v w xs Live Go T IH];subst;intros stack.
  - eapply step with(w:=1);[reflexivity|constructor].
  - replace(S(w+v)) with(w+S v) by lia;eapply step;[destruct t;try(exfalso;eapply Live;reflexivity);cbn [advance tick] in *;now rewrite Go|auto]. Qed.
Lemma ready_only a d v b:NetTemplate.steps a d v b->forall p,a=Ready p Stop->b=Ready p Stop /\v=0.
Proof. induction 1 as [a|a d v t w b E T IH];intros p A;subst a;[auto|]. cbn [NetTemplate.step] in E;inversion E;subst;apply(IH _ eq_refl). Qed.
Lemma ready_case a: {p|a=Ready p Stop}+{forall p,a<>Ready p Stop}.
Proof. destruct a;try (right;discriminate);destruct k;[left;eexists;reflexivity|right;discriminate|right;discriminate]. Qed.
Lemma inside s env stack a t w:(forall p,a<>Ready p Stop)->NetTemplate.step a=(t,w)->advance(Generating s env a stack)=(Generating s env t stack,w).
Proof. intros L E;destruct a;try match goal with k:continuation|-_=>destruct k end;
  try (exfalso;eapply L;reflexivity);cbn [advance];rewrite E;reflexivity. Qed.
Lemma generate_lift s env stack a d v b:NetTemplate.steps a d v b ->forall p,b=Ready p Stop ->
  exists e,ticks(Generating s env a stack)e(S v)(Resume s env(p::stack)) /\e<=S d.
Proof.
  induction 1 as [a|a d v t w b E T IH];intros p End.
  - subst;exists 1;split;[eapply step with(w:=1);[reflexivity|constructor]|lia].
  - destruct(ready_case a) as [[q ->]|A].
    + cbn [NetTemplate.step] in E;inversion E;subst;destruct(ready_only _ _ _ _ T q eq_refl)as [Q Z];injection Q as <-;subst v.
      exists 1;split;[eapply step with(w:=1);[reflexivity|constructor]|lia].
    + destruct(IH _ End)as [e [Run Bound]];exists(S e);split;[replace (S(w+v)) with(w+S v) by lia;eapply step with (w:=w) (b:=Generating s env t stack);[apply inside;assumption|exact Run]|lia]. Qed.

Definition bound n:=10*(PRAMScan.scan_depth n+10).
Definition emit_fee k n :=(stamp k+1)*(generation_fee(bound n)+6*bound n+30).
Lemma digits_scan n:length(numeral n)<=PRAMScan.scan_depth n.
Proof. destruct n;[cbn;lia|rewrite <- (clock_length(S n));apply Nat.le_refl]. Qed.
Lemma fields_fit n j :j<=PRAMScan.scan_depth n->let xs:=fields n (n-1)(2^j) in fits_wire 0(bound n)(arguments xs) /\
  agents(arguments xs)<=bound n /\forall i,i<length xs->length(nth i xs [])<=bound n.
Proof.
  intros J xs;pose proof(digits_scan n) as N.
  assert (L:length(numeral(n-1))<=length(numeral n)) by (unfold numeral;rewrite !digits_length;apply Nat.log2_up_le_mono;lia).
  assert (P:length(numeral(2^j))=S j) by (unfold numeral;rewrite digits_length,Nat.log2_up_succ_pow2 by lia;reflexivity).
  destruct(stream_size(numeral n)) as [Cn An],(stream_size(numeral(n-1)))as [Cl Al],(stream_size(numeral(2^j)))as [Cp Ap].
  assert(C:copyable(arguments xs)) by (unfold xs,arguments,fields;cbn [map chain];repeat constructor;assumption).
  assert(A:agents(arguments xs)<=bound n) by (unfold xs,arguments,fields,bound;cbn [map chain agents];lia).
  pose proof(height_size _ C);split;[unfold fits_wire,wire_depth,wire_size;cbn [Nat.pow];intuition lia|split;[exact A|]].
  intros [|[|[|i]]] I;cbn [xs fields nth length] in I|-*;unfold bound;lia. Qed.
Lemma issue phase k n j spec stack :j<=PRAMScan.scan_depth n ->proper spec 3 ->sites spec<=stamp k ->
  let args:=fields n(n-1)(2^j) in let data:=arguments args in exists d v,
    ticks(CopyArgs spec phase (Job(Local Dup)data[])stack)d v(Resume phase data(expand spec args::stack)) /\ d+5<=emit_fee k n /\v+5<=emit_fee k n.
Proof. intros J P Max args data;destruct(fields_fit _ _ J) as [F [A W]];fold args data in F,A,W.
  destruct(generate spec args (bound n) P F A W Stop)as [da [va [Gen [D V]]]];
  destruct F as [C [H T]];pose proof(height_size _ C);destruct(joined_copy data C) as [dc [vc [Cp [Dc Vc]]]].
  destruct(generate_lift phase data stack _ _ _ _ Gen _ eq_refl)as [e [Run E]].
  eexists;eexists;split;[eapply link_runs;[apply copied;exact Cp|exact Run]|unfold emit_fee;nia]. Qed.
Definition rev_codes n j len w :=rev(map (fun i=>command_code 6 w (PRAMState.add_round n 4 i))(seq j len)).
Lemma scan_segment k n w j bs yes stack :j+length bs<=PRAMScan.scan_depth n ->exists d v,
  ticks(Loop(stream bs)yes(arguments(fields n(n-1)(2^j)))stack)d v
    (Loop Nil yes (arguments(fields n(n-1)(2^(j+length bs))))(rev_codes n j(length bs)w++stack)) /\
  d<=length bs*emit_fee k n /\v<=length bs*emit_fee k n.
Proof.
  revert j stack;induction bs as [|b bs IH];intros j stack J.
  - rewrite Nat.add_0_r;exists 0,0;split;[constructor|cbn;lia].
  - cbn [length] in J;set (data:=arguments(fields n(n-1)(2^j)));set(yesno:=Bump(stream bs)yes).
    assert (P:proper scan_site 3) by exact(proj1(proj2(present_sites k))).
    assert (M:sites scan_site<=stamp k) by (apply (stamp_max sites (prefix_sites k++[scan_site;final_site true;final_site false]));apply in_or_app;right;now left).
    destruct(issue yesno k n j scan_site stack ltac:(lia) P M)as [ds [vs [Start [D V]]]];rewrite (scan_value _ _ j w) in Start.
    set(cmd:=command_code 6 w(PRAMState.add_round n 4 j))in *;destruct(IH (S j)(cmd::stack)ltac:(lia))as [dt [vt [Rest [Dt Vt]]]].
    assert (B:ticks(Resume yesno data(cmd::stack))3 3(Loop(stream bs)yes(arguments(fields n(n-1)(2^S j)))(cmd::stack))).
    { unfold yesno,data,arguments,fields;cbn [map chain];rewrite <-shifted_power;do 3(eapply step with(w:=1);[reflexivity|]);constructor. }
    cbn [length];replace(j+S(length bs))with(S j+length bs)by lia;unfold rev_codes;cbn [seq map rev];rewrite <-app_assoc;cbn [app];fold(rev_codes n(S j)(length bs)w);fold cmd.
    eexists;eexists;split;[eapply step with(w:=1);[reflexivity|];eapply link_runs;[exact Start|eapply link_runs;[exact B|exact Rest]]|rewrite Nat.mul_succ_l;lia]. Qed.
Lemma prefix_segment k n rs clock yes stack :Forall(fun s=>proper s 3 /\sites s<=stamp k)rs ->
  let data:=arguments(fields n(n-1)1) in exists d v,ticks(Prefix rs clock yes data stack)d v
    (Loop clock yes data(rev(map(fun r=>expand r (fields n(n-1)1))rs)++stack)) /\
  d<=1+length rs*emit_fee k n /\v<=1+length rs*emit_fee k n.
Proof.
  intros F;revert stack;induction F as [|r rs [P M] _ IH];intros stack data.
  - exists 1,1;split;[eapply step with(w:=1);[reflexivity|constructor]|cbn;lia].
  - destruct(issue (NextSites rs clock yes) k n 0 r stack ltac:(lia) P M)as [di [vi [T [D V]]]].
    change(2^0)with 1 in T;fold data in T;destruct(IH(expand r(fields n(n-1)1)::stack)) as [ds [vs [S0 [Ds Vs]]]].
    cbn [map rev length];rewrite <-app_assoc;cbn [app];eexists;eexists;split.
    + eapply step with(w:=1);[reflexivity|];eapply link_runs;[exact T|eapply step with(w:=1);[reflexivity|exact S0]].
    + rewrite Nat.mul_succ_l;lia. Qed.
Fixpoint reverse_join stack tail:=match stack with []=>tail|p::tl=>reverse_join tl (Seq p tail) end.
Lemma finish_fold stack tail:ticks(Fold stack tail)(S(length stack))(S(length stack))(Output(around(reverse_join stack tail))).
Proof. revert tail;induction stack;intros tail;eapply step with(w:=1);[reflexivity|constructor|reflexivity|apply IHstack]. Qed.
Lemma join_app xs ys p:reverse_join(xs++ys)p=reverse_join ys(reverse_join xs p).
Proof. revert p;induction xs;cbn;auto. Qed.
Lemma join_schedule w cs:reverse_join(rev(map(command_code 6 w)cs))(Op Identity)=schedule 6 w cs.
Proof.
  assert (A:forall xs ys,reverse_join(rev(map(command_code 6 w)xs))ys=fold_right (fun c z=>Seq(command_code 6 w c)z)ys xs).
  { induction xs;intros;cbn [map rev fold_right];[reflexivity|rewrite join_app,IHxs;reflexivity]. }
  rewrite A;induction cs;cbn [schedule fold_right];congruence. Qed.

Lemma dispose_fields t d v stack:trace t d v []->ticks(Dispose t stack)(S d)(S v)(Fold stack(Op Identity)).
Proof. intro T;remember (@nil tree)as xs eqn:X in T;induction T as [xs|t b d v w xs Live Go T IH];subst;
  [eapply step with(w:=1);[reflexivity|constructor]|replace(S(w+v))with(w+S v)by lia;eapply step;[destruct t;try(exfalso;eapply Live;reflexivity);cbn [advance tick] in *;now rewrite Go|auto]]. Qed.
Lemma scans_list n k:PRAMState.scan_commands n 4 k=map(PRAMState.add_round n 4)(seq 0 k).
Proof. induction k;cbn [PRAMState.scan_commands];[reflexivity|rewrite IHk,seq_S,map_app;reflexivity]. Qed.
Definition emit_bound k n:=(PRAMScan.scan_depth n+12)*(emit_fee k n+5*bound n+20).
Definition begin_frame k words :=let n:=words/4 in Prefix(prefix_sites k)(stream(clockword n))
  ((words mod 4=?0)&&negb(n=?0))(arguments(fields n(n-1)1)) [].
Theorem emit_program k words h w:let n:=words/4 in exists d v,
  ticks(begin_frame k words)d v(Output(application 6 h 0 w(FrameDriver.driver words k)5)) /\
  d<=emit_bound k n /\v<=emit_bound k n.
Proof.
  intros n;set(k0:=PRAMScan.scan_depth n);set(yes:=(words mod 4=?0)&&negb(n=?0)).
  set(nodes:=FrameDriver.columns n++[FrameDriver.frame n k]);set(cs:=PRAMState.scan_commands n 4 k0);set(last:=FrameDriver.finish words n).
  assert (valid:Forall (fun s=>proper s 3 /\sites s<=stamp k)(prefix_sites k)).
  { apply Forall_forall;intros x I;split;[apply (proj1(Forall_forall _ _) (proj1(present_sites k)))|apply (stamp_max sites (prefix_sites k++[scan_site;final_site true;final_site false])),in_or_app;left];assumption. }
  destruct(prefix_segment k n (prefix_sites k)(stream(clockword n))yes [] valid)as [dp [vp [Pre [Dp Vp]]]].
  rewrite app_nil_r,(prefix_value _ n _ _ w) in Pre;change(NetFrameWidth.prepared n k) with nodes in Pre;
  change(length(prefix_sites k))with 4 in Dp,Vp.
  set(before:=rev(map(command_code 6 w)nodes)).
  destruct(scan_segment k n w 0 (clockword n) yes before ltac:(rewrite clock_length;lia))as [ds [vs [Scan [Ds Vs]]]].
  rewrite clock_length in Scan,Ds,Vs;fold k0 in Scan,Ds,Vs;cbn [Nat.add] in Scan.
  set(mid:=rev(map(command_code 6 w)cs)). assert (Eq:rev_codes n 0 k0 w=mid) by (unfold mid,rev_codes,cs;rewrite scans_list,map_map;reflexivity).
  rewrite Eq in Scan;set(st:=mid++before).
  assert (Final:sites(final_site yes)<=stamp k) by (apply (stamp_max sites (prefix_sites k++[scan_site;final_site true;final_site false])),in_or_app;right;destruct yes;[right;left|right;right;left];reflexivity).
  destruct(issue Last k n k0 (final_site yes)st ltac:(unfold k0;lia) (proj2(proj2(present_sites k))yes)Final) as [df [vf [End [Df Vf]]]].
  change yes with ((words mod 4=?0)&&negb(n=?0)) in End;rewrite (final_value words n _ w eq_refl) in End;fold last in End.
  set(data:=arguments(fields n(n-1)(2^k0)));destruct(fields_fit n k0 ltac:(unfold k0;lia)) as [[Copy [Dep Size]] [A W]];fold data in Copy,A;
  destruct(joined_erase data Copy)as [de [ve [Erase [De Ve]]]];pose proof(height_size _ Copy).
  set(stack:=command_code 6 w last::st);pose proof(dispose_fields _ _ _ stack Erase)as Cleanup;pose proof(finish_fold stack (Op Identity))as Folding.
  assert (List:stack=rev(map(command_code 6 w)(FrameDriver.driver words k))).
  { unfold stack,st,mid,before,nodes,cs,last,FrameDriver.driver;fold n k0;unfold FrameDriver.columns;cbn [List.app map rev];rewrite map_app,rev_app_distr;repeat rewrite <-app_assoc;reflexivity. }
  assert (Len:length stack=k0+5).
  { unfold stack,st,mid,before;cbn [length];rewrite length_app,!length_rev,!length_map;unfold cs;rewrite scans_list,length_map,length_seq;change(length nodes)with 4;lia. }
  assert(FinalCode:around(reverse_join stack(Op Identity))=application 6 h 0 w(FrameDriver.driver words k)5) by (rewrite List,join_schedule;reflexivity).
  rewrite FinalCode in Folding;rewrite Len in Folding.
  fold before in Pre;fold data st in Scan;fold data st in End;fold stack in End.
  eexists;eexists;split.
  - eapply link_runs;[exact Pre|eapply link_runs;[exact Scan|]].
    eapply step with(w:=1);[reflexivity|eapply link_runs;[exact End|eapply step with(w:=1);[reflexivity|eapply link_runs;[exact Cleanup|exact Folding]]]].
  - unfold emit_bound;fold k0;nia.
Qed.
