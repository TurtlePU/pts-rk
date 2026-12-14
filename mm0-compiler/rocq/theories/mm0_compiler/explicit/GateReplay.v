From Stdlib Require Import List PeanoNat Bool Lia.
From PTSrk.MM0Compiler.Explicit Require ArenaChecks PublicFrames StockDispatch.
Import ListNotations.
Import Mixed ReleaseStep.

(** The host saves ordinary comparisons for the independent stock checker.
    All other guards, including saved equality endpoints, run immediately. *)
Definition later d hs (x:state) c :option (event*state):=
 let '(s,h,k):=x in match c with
 | hyp=>match s,nth_error hs k with expr a::r,Some b=>
    Some(assumption a b,(r,h++[proof a (premise k)],S k))|_,_=>None end
 | invoke keep i=>match s with expr a::s'=>match take_args (parameters d i) s' with Some(args,s'')=>
   match take_proofs (premises d i) s'',instantiate d i (rev args) with Some(vs,r),Some(w,b)=>
   if length vs=?length w then let ps:=rev vs in let p:=proof a (apply_rule i (rev args) (map snd ps)) in
   Some(call (map fst ps) w a b,(p::r,stash keep p h,k)) else None|_,_=>None end|_=>None end|_=>None end
 | _=>dispatch d hs x c end.
Definition checks (L:nat->nat->Prop) e:=Forall (fun p:pair=>L (fst p) (snd p)) (links e).
Lemma unpair (L:nat->nat->Prop) xs ys : length xs=length ys ->
 Forall (fun p:pair=>L (fst p) (snd p)) (combine xs ys)->Forall2 L xs ys.
Proof. revert ys;induction xs as [|a xs IH];intros [|b ys] E F;cbn in *;try discriminate;constructor;
 inversion F;subst;auto. Qed.
Lemma deferred_call d hs L k h s s' rest i keep a b args vs expected :
 take_args (parameters d i) s=Some(args,s') ->
 take_proofs (premises d i) s'=Some(vs,rest) -> instantiate d i (rev args)=Some(expected,b) ->
 length vs=length expected -> checks L (call (map fst (rev vs)) expected a b) ->
 let p:=proof a (apply_rule i (rev args) (map snd (rev vs))) in
 step (operations_of d) hs L (expr a::s,h,k) (invoke keep i)
       (call (map fst (rev vs)) expected a b) (p::rest,stash keep p h,k).
Proof. intros A P I E M;apply (take_exact _ _ get_argument) in A as [V ->];
 apply (take_exact _ _ get_proof) in P as [K ->].
 unfold checks in M;cbn [links] in M;apply Forall_app in M as [M Q];inversion Q;subst.
 assert (Op:application (operations_of d) i (rev args) expected b)
 by (split;[now rewrite length_rev|split;congruence]).
 assert (Vs:Forall2 L (map fst (rev vs)) expected)
 by (apply unpair;[now rewrite length_map,length_rev|exact M]).
 pose proof (theorem (operations_of d) hs L rest h k keep i (rev args) (rev vs) expected a b Op Vs (Forall_inv Q)) as T.
 now rewrite !rev_involutive in T. Qed.
Lemma paired_length {A B} (R:A->B->Prop) xs ys : Forall2 R xs ys->length xs=length ys.
Proof. induction 1;cbn;congruence. Qed.
Lemma local_links O hs L K x c e y : step O hs L x c e y ->checks K e->step O hs K x c e y.
Proof. destruct 1;intro F;try solve [econstructor;eauto].
 - eapply hypothesis;[eassumption|exact (Forall_inv F)].
 - unfold checks in F;cbn [links] in F;apply Forall_app in F as [P Q];eapply theorem;
   [exact H|apply unpair;[exact (paired_length _ _ _ H0)|exact P]|exact (Forall_inv Q)]. Qed.
Theorem decision d hs L x c e y : later d hs x c=Some(e,y) /\ checks L e <->
 step (operations_of d) hs L x c e y.
Proof. split.
 - intros [R K];destruct x as [[s h] n];destruct c;cbn [later] in R;
   try solve [eapply local_links;[eapply sound;exact R|exact K]].
   + destruct s as [|[a| | |] r];try discriminate;destruct (nth_error hs n) as [b|] eqn:J;try discriminate.
     inversion R;subst;apply hypothesis;[exact J|exact (Forall_inv K)].
   + destruct s as [|[a| | |] s];try discriminate;
     destruct (take_args _ _) as [[args r]|] eqn:A;try discriminate;
     destruct (take_proofs _ _) as [[vs rest]|] eqn:P;try discriminate;
     destruct (instantiate _ _ _) as [[w b]|] eqn:I;try discriminate;
     destruct (Nat.eqb_spec (length vs) (length w));try discriminate.
     inversion R;subst;eapply deferred_call;eassumption.
 - intro R;split;[|exact (step_links _ _ _ _ _ _ _ R)]. destruct R;cbn [later];
   try solve [apply complete;econstructor;eauto].
   + now rewrite H.
   + pose proof (paired_length _ _ _ H0) as E;rewrite length_map in E.
     destruct H as [<- [<- H]];unfold take_args,take_proofs;
     rewrite (take_rev _ _ get_argument),<-E,(take_rev _ _ get_proof),!rev_involutive,H,length_rev,<-E,Nat.eqb_refl;reflexivity. Qed.
Fixpoint tape d hs x ws :=match ws with []=>Some([],x)|w::rest=>
 match MMBRead.instruction w with Some c=>match later d hs x c with Some(e,y)=>
 match tape d hs y rest with Some(es,z)=>Some((c,e)::es,z)|_=>None end|_=>None end|_=>None end end.
Definition all_checks L es:=Forall (fun p:command*event=>checks L (snd p)) es.
Theorem deferred_exact d hs L ws x es z :
 tape d hs x ws=Some(es,z) /\ all_checks L es <->
 map (fun p:command*event=>Release.word (fst p)) es=MMBRead.tokens ws /\ run (operations_of d) hs L x es z.
Proof. revert x es z;induction ws as [|w ws IH];intros x es z;cbn [tape MMBRead.tokens].
 - split;[intros [[= <- <-] _];split;constructor|intros [E R];destruct es;try discriminate;inversion R;subst;split;constructor].
 - split.
   + intros [T G];destruct (MMBRead.instruction w) as [c|] eqn:C;try discriminate;
     destruct (later d hs x c) as [[e y]|] eqn:S;try discriminate;destruct (tape d hs y ws) as [[q end_]|] eqn:Q;try discriminate.
     inversion T;subst;inversion G;subst;destruct (proj1 (IH _ _ _) (conj Q (Forall_inv_tail G))) as [E R].
     split;[cbn;rewrite E;f_equal;symmetry;now apply MMBRead.instruction_exact|econstructor;[apply decision;split;[exact S|exact (Forall_inv G)]|exact R]].
   + intros [E R];inversion R;subst;try discriminate;cbn in E;injection E as W Rest.
     apply decision in H as [S F];destruct (proj2 (IH _ _ _) (conj Rest H0)) as [Q G].
     split;[rewrite (proj2 (MMBRead.instruction_exact _ _) (eq_sym W)),S,Q;reflexivity|constructor;assumption]. Qed.
Print Assumptions decision.
Print Assumptions deferred_exact.

Definition receive d clause initial ws rep :=
 match tape d (ReleaseMeaning.hypotheses clause) ([],map expr initial,0) ws with
 |Some(es,([proof a p],h,k))=>if k=?length (ReleaseMeaning.hypotheses clause)
 then Some(Release.Body initial (operations_of d) es h a p rep) else None|_=>None end.
Definition obligations (L:nat->nat->Prop) c p:=all_checks L (Release.commands p) /\ L (Release.result p) (ReleaseMeaning.conclusion c).
Theorem received v ls c d initial ws rep p L :
 receive (ArenaChecks.checked v ls c d) c initial ws rep=Some p ->obligations L c p ->
 Release.finished L (ArenaChecks.site_of v) ls c p /\
 map (fun op:command*event=>Release.word (fst op)) (Release.commands p)=MMBRead.tokens ws.
Proof. unfold receive;destruct (tape _ _ _ _) as [[es [[s h] k]]|] eqn:T;try discriminate;
 destruct s as [|[|a w| |] [|x r]];try discriminate;destruct (Nat.eqb_spec k (length (ReleaseMeaning.hypotheses c)));try discriminate.
 intros [= <-] [G Z];subst;destruct (proj1 (deferred_exact _ _ _ _ _ _ _) (conj T G)) as [E R].
 split;[split;[apply ArenaChecks.checked_semantics|auto]|exact E]. Qed.
Lemma public_obligations {g} (F:TheoremFile.file g) c p :
 Forall (StockPlan.observed F) (Release.body_requests c p)->obligations (StockPlan.in_file F) c p.
Proof. intros O;inversion O as [|? ? _ T];subst;apply Forall_app in T as [_ T];apply Forall_app in T as [G T].
 split;[|exact (Forall_inv T)];unfold all_checks;induction (Release.commands p) as [|[cmd e] rest IH];[constructor|].
 cbn [flat_map] in G;apply Forall_app in G as [A B];constructor;
 [apply (Release.event_evidence F (Release.representative p) e A)|apply IH,B]. Qed.

(** The file fold accepts finite operation results, never a proof history.
    A physical row supplies the schema and the words. The public specification
    and the projection of each row supply its name and expression arena.
    Numeric tags and proof choices are computed by the tape interpreter. *)
Record inspections:=Inspect { look:nat->list nat->option (list nat*nat);
 parts_at:nat->nat->option ArenaChecks.congruence; open_at:nat->nat->option ArenaChecks.unfolding }.
Definition proposals choose o:=ArenaChecks.Propose choose (look o) (parts_at o) (open_at o).
Definition site (choose:ReleaseMeaning.clause->ReleaseMeaning.clause->list nat->option ArenaChecks.substitution) :
 ReleaseMeaning.site:=fun c d args=>option_map ArenaChecks.sub (choose c d args).
Inductive material:=metadata | axiom_at (name:nat) (c:ReleaseMeaning.clause)
 | proof_at (name:option nat) (c:ReleaseMeaning.clause) (ops:arena) (views:inspections) (initial:list nat) (representative:nat->nat).
Definition entry:= (MMBRead.row*material)%type.
(** Slot allocation happens in DispatchIO. The raw projection records
    the operand pairs and their stack effects before that allocation. *)
Definition gate a b:=ConversionWire.Gate false false a b None.
Definition effect_of e:=match e with idle=>ConversionWire.silent|push_proof=>ConversionWire.proof_ref
 |assumption a b=>ConversionWire.hypothesis (gate a b)|transport a b=>ConversionWire.convert (gate a b)
 |call xs ys a b=>ConversionWire.theorem_call (map (fun p=>gate (fst p) (snd p)) (combine xs ys)) (gate a b) end.
Definition instruction (p:command*event):=(Release.word (fst p),effect_of (snd p)).
Definition packet raw r ws:=PhysicalRelease.Packet r (fst (MMBRead.leading raw)) (snd (MMBRead.leading raw)) ws.
Definition data_packet r:=match MMBRead.kind r,MMBRead.result r with
 |4,Some n=>Some (packet r (ConversionWire.sort_row (BinNat.N.to_nat n)) [])
 |(5|13),Some n=>Some (packet r (ConversionWire.op_row (MMBRead.kind r) (map BinNat.N.to_nat (MMBRead.args r))
                                      (BinNat.N.to_nat n) (MMBRead.schema r)) [])|_,_=>None end.
Definition install v spec st (x:entry) : option (Release.row*Release.state):=
 let '(k,ls):=st in let '(r,role):=x in match role with
 | metadata=>option_map (fun p=>(Release.Row p Release.data,st)) (data_packet r)
 | axiom_at name c=>match MMBRead.schema r,MMBRead.commands r with Some us,None=>
   if (MMBRead.kind r=?2)&&ReleaseMeaning.agrees spec k name true c then
   Some(Release.Row (packet r (ConversionWire.assertion 2 (map BinNat.N.to_nat (MMBRead.args r)) us None) [])
     (Release.assume name c),(S k,ReleaseMeaning.Law c (ReleaseMeaning.axiom_name name)::ls)) else None|_,_=>None end
 | proof_at name c d o initial rep=>match MMBRead.schema r,MMBRead.commands r with Some us,Some ws=>
   let kind:=match name with Some _=>6|None=>14 end in
   if (MMBRead.kind r=?kind) && match name with Some n=>ReleaseMeaning.agrees spec k n false c|None=>true end
   then match receive (ArenaChecks.checked (proposals v o) ls c d) c initial ws rep with Some p=>
    let code:=map instruction (Release.commands p) in
    Some(Release.Row (packet r (ConversionWire.assertion kind (map BinNat.N.to_nat (MMBRead.args r)) us (Some(code,gate (Release.result p) (ReleaseMeaning.conclusion c)))) ws)
       (Release.prove name c p),(match name with Some _=>S k|None=>k end,ReleaseMeaning.Law c (ReleaseMeaning.derived (Release.proof p))::ls))
   |None=>None end else None|_,_=>None end end.
Definition row_obligations L r:=match Release.meaning r with Release.prove _ c p=>obligations L c p|_=>True end.
Lemma words_of xs : map fst (map instruction xs)=map (fun p:command*event=>Release.word (fst p)) xs.
Proof. induction xs;cbn;congruence. Qed.
Lemma installed v spec st x r u L : install v spec st x=Some(r,u)->row_obligations L r->
 Release.shape r /\ PhysicalRelease.aligned (Release.packet r) /\ Release.replay_row (site v) spec L st (Release.meaning r) u.
Proof. destruct x as [raw [|n c|name c d o initial rep]],st as [k ls];cbn [install].
 - unfold data_packet;destruct (MMBRead.kind raw) as [|[|[|[|[|[|[|[|[|[|[|[|[|[|n]]]]]]]]]]]]]],
   (MMBRead.result raw);intros H;inversion H;subst;repeat split;try constructor.
 - destruct (MMBRead.schema raw),(MMBRead.commands raw);try discriminate;destruct (_ && _) eqn:T;try discriminate.
   intros [= <- <-] _;apply andb_true_iff in T as [_ Ag];repeat split;apply Release.axiom_,Ag.
 - destruct (MMBRead.schema raw),(MMBRead.commands raw) as [ws|];try discriminate;destruct (_ && _) eqn:T;try discriminate.
   destruct (receive _ _ _ _ _) as [p|] eqn:R;try discriminate;intros [= <- <-] G;
   apply andb_true_iff in T as [_ Ag];destruct (received _ _ _ _ _ _ _ _ _ R G) as [Done E].
   split;[cbn [Release.shape Release.raw Release.packet Release.meaning packet PhysicalRelease.decoded];
      rewrite words_of;auto|];split;[unfold PhysicalRelease.aligned;cbn [Release.packet packet PhysicalRelease.decoded PhysicalRelease.commands PhysicalRelease.proof_code];now rewrite words_of|].
   destruct name;[apply Release.publish|apply Release.private];auto. Qed.
Fixpoint prefix v spec st xs:=match xs with []=>Some([],st)|x::rest=>match install v spec st x with
 |Some(r,u)=>match prefix v spec u rest with Some(rs,w)=>Some(r::rs,w)|None=>None end|None=>None end end.
Theorem prefix_from_bytes v spec xs : forall st prior rs final L,
 Release.history (site v) spec L prior st->prefix v spec st xs=Some(rs,final)->
 Forall (row_obligations L) rs-> Release.history (site v) spec L (prior++rs) final /\
 Forall (fun r=>PhysicalRelease.aligned (Release.packet r)) rs.
Proof. induction xs as [|x xs IH];intros st prior rs final L H;cbn [prefix].
 - intros [= <- <-] _;rewrite app_nil_r;split;auto;constructor.
 - destruct (install _ _ _ _) as [[r u]|] eqn:R;try discriminate;
   destruct (prefix _ _ _ _) as [[tl w]|] eqn:P;try discriminate;intros [= <- <-] F.
   destruct (installed _ _ _ _ _ _ _ R (Forall_inv F)) as [S [A J]].
   destruct (IH u (prior++[r]) _ _ L (Release.more _ _ _ _ _ _ _ H S J) P (Forall_inv_tail F)) as [B C].
   split;[rewrite <-app_assoc in B;exact B|constructor;assumption]. Qed.
Lemma rows_public {g} (F:TheoremFile.file g) pooling rs : Forall (StockPlan.observed F) (flat_map (Release.requests pooling) rs)->
 Forall (row_obligations (StockPlan.in_file F)) rs.
Proof. induction rs as [|r rs IH];intro O;[constructor|];cbn [flat_map] in O;apply Forall_app in O as [A B].
 constructor;[|apply IH,B];unfold Release.requests in A;apply Forall_app in A as [_ A];unfold row_obligations;
 destruct (Release.meaning r);try exact I;eapply public_obligations,A. Qed.
Fixpoint pair_rows (raw:list MMBRead.row) (views:list material) : option (list entry) :=
 match raw,views with _,[]=>Some []|r::rs,v::vs=>option_map (cons (r,v)) (pair_rows rs vs)|_,_=>None end.
Definition physical_prefix v spec m views:=match MMBRead.read m with Some rs=>match pair_rows rs views with
 |Some xs=>prefix v spec (0,[]) xs|None=>None end|None=>None end.
Theorem public_history {g} (F:TheoremFile.file g) m v spec views pooling rs final :
 physical_prefix v spec m views=Some(rs,final)->
 Forall (StockPlan.observed F) (flat_map (Release.requests pooling) rs)->
 Release.history (site v) spec (StockPlan.in_file F) rs final /\
 Forall (fun r=>PhysicalRelease.aligned (Release.packet r)) rs.
Proof. unfold physical_prefix;destruct (MMBRead.read m) as [raw|];try discriminate;
 destruct (pair_rows raw views) as [xs|];try discriminate;intros P O.
 exact (prefix_from_bytes v spec xs (0,[]) [] rs final _ (Release.empty _ _ _) P (rows_public _ _ _ O)). Qed.
Print Assumptions received.
Print Assumptions public_history.

Definition equality p := Nat.eqb (fst p) (snd p).
Definition source_gate r := match Release.meaning r with Release.prove _ c p=>
 forallb (fun op:command*event=>forallb equality (links (snd op))) (Release.commands p) &&
 (Release.result p=?ReleaseMeaning.conclusion c)|_=>true end.
Lemma source_gate_exact r : source_gate r=true->row_obligations eq r.
Proof. unfold source_gate,row_obligations;destruct (Release.meaning r);try tauto;
 rewrite andb_true_iff,Nat.eqb_eq;intros [A B];split;auto;apply Forall_forall;intros op O;
 apply (proj1 (forallb_forall _ _) A) in O;apply Forall_forall;intros g J;
 apply (proj1 (forallb_forall _ _) O) in J;apply Nat.eqb_eq,J. Qed.
Theorem source_history m v spec views rs st : physical_prefix v spec m views=Some(rs,st)->
 forallb source_gate rs=true->Release.history (site v) spec eq rs st /\ Forall (fun r=>PhysicalRelease.aligned (Release.packet r)) rs.
Proof. unfold physical_prefix;destruct (MMBRead.read m);try discriminate;destruct (pair_rows _ _);try discriminate.
 intros P A;apply (prefix_from_bytes v spec l0 (0,[]) [] rs st eq (Release.empty _ _ _) P),Forall_forall;
 intros r I;apply source_gate_exact,(proj1 (forallb_forall _ _) A),I. Qed.
Theorem emitted_byte_bound m v spec views rs st k table :physical_prefix v spec m views=Some(rs,st)->
 forallb source_gate rs=true->length (DispatchIO.emit (Release.common k table rs))<=
 490+1022*Release.D table rs+438*Release.P rs.
Proof. intros P A;destruct (source_history _ _ _ _ _ _ P A) as [H F].
 apply Forall_map in F;pose proof (Release.emitted_bounds k table rs _ _ _ H ByteRelease.width ByteRelease.widths
   eq_refl eq_refl F) as B.
 rewrite (DispatchIO.writer _ (Release.compatible_file _ _ _ _ k table H)),ByteRelease.serialized_size;exact (proj1 B). Qed.
Print Assumptions emitted_byte_bound.
