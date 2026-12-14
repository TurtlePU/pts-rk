From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget CompactMachine CompactScope ParallelJudgments RecordRequests RAMFileLayout RAMPlacement CompactRecords.
From PTSrk.ExplicitPTS.research Require RadixPoolSites RadixAddressed RadixArgumentLayout.
Import ListNotations.
Set Implicit Arguments.
Definition producer:=(nat*(nat*code))%type.
Definition edge:=option(producer*nat).
Definition declarations:=nat->option(nat*nat).
Definition fields c p (d:declarations):option producer:=match c with
 | application_code A B l r=>Some(S p+RadixArgumentLayout.raw_size A,(RadixArgumentLayout.proof_right p c,r))
 | use_code i r=>option_map(fun q=>(snd q,(S p,r)))(d i)|_=>None end.
Definition add (pr:option producer)(decl:option(nat*nat)):edge:=match pr,decl with Some x,Some(p,_)=>Some(x,p)|_,_=>None end.
Fixpoint edges c p (d:declarations):list edge:=let l:=RadixArgumentLayout.proof_left p c in let r:=RadixArgumentLayout.proof_right p c in match c with
 |occurrence _|sort_code _=>[]|product_code a b=>edges a l d++edges b r d
 |lambda_code a _ b|application_code _ _ a b=>None::None::edges a l d++edges b r d
 |cast_code a b _ _=>None::None::None::None::edges a l d++edges b r d
 |use_code i a=>add(fields a(S p)d)(d i)::edges a(S p)d end.
Definition pair t p:=match t with ClosedTarget.node prod_tag A _=>Some(S p,S p+RadixArgumentLayout.raw_size A)|_=>None end.
Fixpoint index lib p:declarations:=match lib with empty_lib=>fun _=>None|next_entry prev code ty=>
 let i:=S p+RadixArgumentLayout.lib_size prev in let d:=index prev(S p)in
 fun j=>if j=?ParallelJudgments.entries prev then pair ty(i+RadixArgumentLayout.proof_size code)else d j end.
Fixpoint file lib p:list edge:=match lib with empty_lib=>[]|next_entry prev code ty=>None::edges code(S p+RadixArgumentLayout.lib_size prev)(index prev(S p))++file prev(S p)end.
Definition body_ok(sites:list RadixPoolSites.site)(codes:list(nat*code))(pr:option producer)(sl:option nat):=match pr,sl with
 |Some(p,(a,c)),Some i=>nth_error sites i=Some(true,p) /\ In(a,c)codes|None,None=>True|_,_=>False end.
Definition declared_ok sites (physical:declarations)(logical:RadixAddressed.address_directory):=forall i,match physical i,logical i with
 |Some(domain,body),Some j=>nth_error sites j=Some(false,domain) /\nth_error sites(S j)=Some(true,body)|None,None=>True|_,_=>False end.
Definition edge_ok sites codes (e:edge)(s:RadixAddressed.slots):=match e,s with
 |Some((b,(r,c)),a),Some(i,j)=>nth_error sites i=Some(true,b) /\nth_error sites j=Some(false,a) /\ In(r,c)codes|None,None=>True|_,_=>False end.
Lemma link sites codes r i (D:declarations)L j:body_ok sites codes r i->declared_ok sites D L->edge_ok sites codes(add r(D j))(RadixAddressed.connect i(L j)).
Proof. intros Body All;specialize(All j);destruct r as[[b[a c]]|],i as[i|],(D j)as[[d h]|],(L j)as[k|];cbn[body_ok edge_ok add RadixAddressed.connect]in *;tauto. Qed.
Lemma first_record c i:In(i,c)(RadixArgumentLayout.labels c i). Proof. destruct c;left;reflexivity. Qed.
Lemma children_in {A}(z:A)(xs ys zs:list A):incl(z::xs++ys)zs->incl xs zs /\incl ys zs.
Proof. intro I;split;intros x H;apply I;right;apply in_or_app;auto. Qed.
Definition verified sites codes c p b D L:=body_ok sites codes(fields c p D)(RadixAddressed.source(RadixAddressed.assign c b L)) /\
 Forall2(edge_ok sites codes)(edges c p D)(RadixAddressed.links(RadixAddressed.assign c b L)).
Lemma size_inline c p:length(RadixPoolSites.inline_at c p)=RadixAddressed.inline_count c.
Proof. rewrite RadixPoolSites.inline_count;apply RadixAddressed.inline_length. Qed.
Theorem code_exact sites codes c:forall p b D L,RadixAddressed.region sites b(RadixPoolSites.inline_at c p)->incl(RadixArgumentLayout.labels c p)codes->declared_ok sites D L->verified sites codes c p b D L.
Proof. induction c;intros p b D L Region Inside Dir;unfold verified in *;cbn [fields edges RadixAddressed.assign RadixAddressed.source RadixAddressed.links];try solve[split;[exact I|constructor]].
 all:tryif (let t:=type of IHc1 in idtac) then (
  cbn [RadixArgumentLayout.labels]in Inside;destruct(@children_in _ _ _ _ _ Inside)as[IL IR];cbn [RadixPoolSites.inline_at]in Region;
  first[let R0:=fresh in destruct(RadixAddressed.region_tail Region)as[Root R0];clear Region;rename R0 into Region|idtac];
  destruct(RadixAddressed.regions _ _ Region)as[RL RR];rewrite size_inline in RR;
  destruct(IHc1 _ _ _ _ RL IL Dir)as[Left Ls];destruct(IHc2 _ _ _ _ RR IR Dir)as[Right Rs];rewrite ?RadixAddressed.assign_count;
  split;[first[exact I|split;[exact Root|apply IR,first_record]]|repeat first[apply Forall2_cons;[exact I|]|apply Forall2_app;assumption]]) else idtac.
 cbn [RadixArgumentLayout.labels]in Inside;assert(Arg:incl(RadixArgumentLayout.labels c(S p)) codes)by(intros x X;apply Inside;now right).
 cbn [RadixPoolSites.inline_at]in Region;destruct(IHc _ _ _ _ Region Arg Dir)as[Body Rest];split.
 - specialize(Dir id);destruct(D id)as[[d h]|],(L id)as[j|];cbn [option_map body_ok]in *;try tauto;split;[exact(proj2 Dir)|apply Arg,first_record].
 - constructor;[apply link;assumption|assumption]. Qed.
Lemma self_decl sites t p b:RadixAddressed.region sites b(RadixPoolSites.declared_at t p)->match pair t p,t with
 |Some(a,z),ClosedTarget.node prod_tag _ _=>nth_error sites b=Some(false,a) /\nth_error sites(S b)=Some(true,z)|None,_=>True|_,_=>False end.
Proof. destruct t as[| | |[| |]a z];cbn [pair RadixPoolSites.declared_at];intros;try exact I.
 destruct(RadixAddressed.region_tail H)as[A B];destruct(RadixAddressed.region_tail B)as[C D];auto. Qed.
Lemma count lib b:RadixAddressed.count(RadixAddressed.assign_file lib b)=ParallelJudgments.entries lib.
Proof. induction lib in b|-*;cbn [RadixAddressed.assign_file RadixAddressed.count ParallelJudgments.entries];congruence. Qed.
Theorem file_exact sites codes lib:forall p b,RadixAddressed.region sites b(RadixPoolSites.file_at lib p)->incl(RadixArgumentLayout.records lib p)codes->
 declared_ok sites(index lib p)(RadixAddressed.directory(RadixAddressed.assign_file lib b)) /\
 Forall2(edge_ok sites codes)(file lib p)(RadixAddressed.request_links(RadixAddressed.assign_file lib b)).
Proof. induction lib as[|prev IH c ty];intros p b Reg Inc;[split;[intro j;exact I|constructor]|].
 cbn[RadixPoolSites.file_at]in Reg;destruct(RadixAddressed.regions _ _ Reg)as[Rd Ry];destruct(RadixAddressed.regions _ _ Ry)as[Rc Rp];
 rewrite RadixPoolSites.declared_count,RadixAddressed.declared_length in Rc,Rp;rewrite size_inline in Rp.
 cbn[RadixArgumentLayout.records]in Inc;destruct(IH (S p) _ Rp (fun x At=>Inc x(in_or_app _ _ _ (or_intror At))))as[D Tail].
 destruct(@code_exact sites codes c _ _ _ _ Rc (fun x At=>Inc x(in_or_app _ _ _ (or_introl At)))D)as[Body Edges].
 cbn [index RadixAddressed.assign_file RadixAddressed.directory RadixAddressed.request_links file];split.
 - intro j;unfold RadixAddressed.install;rewrite count;destruct(j=?ParallelJudgments.entries prev);[pose proof(@self_decl sites ty _ b Rd)as Shape;destruct ty as[| | |[| |]a z];exact Shape|apply D].
 - constructor;[exact I|now apply Forall2_app]. Qed.
Theorem assigned lib:Forall2(edge_ok(RadixPoolSites.file_at lib 0)(RadixArgumentLayout.records lib 0))(file lib 0)(RadixAddressed.request_links(RadixAddressed.assign_file lib 0)).
Proof. apply(@file_exact _ _ lib 0 0 (fun i s E=>E)(incl_refl _)). Qed.
Print Assumptions assigned.
