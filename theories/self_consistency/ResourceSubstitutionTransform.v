(** Total pure occurrence-proof substitution. The computation inspects only
    original source/proof shapes and the supplied stream. Replacement proofs
    are returned literally, never recursively traversed or checked. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceTyping
  ResourceAnalysisShift ResourceSubstitutionGeneral ResourceSubstitutionSplice.
Import ListNotations.

Module ResourceSubstitutionTransform.
Import ResourceTyping.ResourceTyping ResourceSubstitutionSplice.ResourceSubstitutionSplice.

Inductive error := BadProofShape | UnsupportedProduct | BadArgumentList
  | NeedReplacement | UnusedStream.
Inductive result := Done (output:code) (used:list(code*code)) (rest:list code)
  | Failed (why:error).

Definition map_output (f:code->code)(r:result) : result :=
 match r with Done d used rest=>Done(f d)used rest |Failed e=>Failed e end.

Fixpoint walk_list (visit:code->list code->result)(ds:code)(stream:list code)
 {struct ds} : result :=
 match ds with
 |Atom GEmpty=>Done rnil [] stream
 |Pair(Atom GExtend)(Pair q tail)=>
   match visit q stream with
   |Failed e=>Failed e
   |Done q' used rest=>match walk_list visit tail rest with
     |Failed e=>Failed e
     |Done tail' used' rest'=>Done(rcons q' tail')(used++used')rest'
     end
   end
 |_=>Failed BadArgumentList
 end.

Fixpoint walk {n}(k:nat)(M:Term nat n)(d:code)(stream:list code)
 {struct M} : result :=
 match M with
 |𝓤 _=>match d with Atom CSort=>Done rconst [] stream |_=>Failed BadProofShape end
 |Π _ _=>Failed UnsupportedProduct
 |var i=>match d with
   |Pair(Atom CVar) A=>if Nat.eqb(fin_number i)k then
      match stream with []=>Failed NeedReplacement|q::rest=>Done q [(A,q)]rest end
      else Done(rvar A)[]stream
   |_=>Failed BadProofShape end
 |lam ann body=>match d with Pair(Atom CAbstraction) db=>
     map_output rabs(walk(S k)body db stream)
   |_=>Failed BadProofShape end
 |app f u=>match d with Pair(Atom CApplication)(Pair df ds)=>
     match walk k f df stream with
     |Failed e=>Failed e
     |Done df' used rest=>match walk_list(walk k u)ds rest with
       |Failed e=>Failed e
       |Done ds' used' rest'=>Done(rapp df' ds')(used++used')rest'
       end
     end
   |_=>Failed BadProofShape end
 end.

Fixpoint read_stream (ds:code) : option(list code) :=
 match ds with
 |Atom GEmpty=>Some []
 |Pair(Atom GExtend)(Pair q tail)=>
   match read_stream tail with Some qs=>Some(q::qs)|None=>None end
 |_=>None end.
Definition close_walk {n} k(M:Term nat n)d stream : result :=
 match walk k M d stream with
 |Done out used []=>Done out used []
 |Done _ _ (_::_)=>Failed UnusedStream
 |Failed e=>Failed e end.

Inductive Inputs (selected:nat) {n}(u:Term nat n) :
 list code->list code->list context->Prop :=
| inputs_nil : Inputs selected u [] [] []
| inputs_cons A q D As qs Ds : infer selected u q=Some(D,A) ->
 Inputs selected u As qs Ds -> Inputs selected u(A::As)(q::qs)(D::Ds).

Lemma inputs_lengths selected n(u:Term nat n) As qs Ds :
 Inputs selected u As qs Ds -> length As=length qs /\ length Ds=length As.
Proof. intro H;induction H;cbn;intuition. Qed.
Lemma inputs_app selected n(u:Term nat n) As Bs qs Ds :
 Inputs selected u(As++Bs)qs Ds ->
 exists xs ys Xs Ys,qs=xs++ys /\ Ds=Xs++Ys /\
 Inputs selected u As xs Xs /\ Inputs selected u Bs ys Ys.
Proof.
 revert qs Ds;induction As as[|A As IH];intros qs Ds H.
 - exists [],qs,[],Ds;repeat split;auto;constructor.
 - inversion H;subst.
   match goal with Htail:Inputs _ _ (As++Bs) _ _ |- _=>
    destruct(IH _ _ Htail)as[xs[ys[Xs[Ys[-> [-> [Hx Hy]]]]]]] end.
   exists(q::xs),ys,(D::Xs),Ys;repeat split;auto;constructor;assumption.
Qed.
Lemma combine_app_exact (As Bs qs rs:list code) : length As=length qs ->
 combine(As++Bs)(qs++rs)=combine As qs++combine Bs rs.
Proof.
 revert qs;induction As as[|A As IH];intros[|q qs]H;cbn in *;
 try discriminate;auto. f_equal;apply IH;lia.
Qed.


Fixpoint lift_term (k:nat) {n}(u:Term nat n) : Term nat(k+n) :=
 match k with 0=>u |S j=>shift(lift_term j u) end.
Lemma lift_term_infer selected k n(u:Term nat n) q D A :
 infer selected u q=Some(D,A) ->
 infer selected(lift_term k u)q=Some(lift_context k D,A).
Proof.
 intro H;induction k;[now rewrite lift_context_zero|].
 cbn[lift_term].
 pose proof(ResourceAnalysisShift.ResourceAnalysisShift.infer_shift selected 0 (k+n)(lift_term k u)q)as E.
 rewrite ResourceAnalysisShift.ResourceAnalysisShift.shift_term_zero in E.
 cbn[Nat.add]in E;rewrite IHk in E;rewrite lift_context_succ;exact E.
Qed.

Lemma push_selected k n(u:Term nat n)(i:Fin(S(k+n))) :
 fin_number i=k -> @push nat k n u i=lift_term k u.
Proof.
 revert i;induction k;intros i H;dependent elimination i.
 - reflexivity.
 - cbn[fin_number]in H;discriminate.
 - cbn[fin_number]in H;discriminate.
 - cbn[fin_number]in H;injection H as H.
   cbn[push fin_match lift_term];now rewrite IHk.
Qed.
Lemma push_other k n(u:Term nat n)(i:Fin(S(k+n))) :
 fin_number i<>k -> exists j:Fin(k+n),
 @push nat k n u i=var j /\ fin_number j=lower_index k(fin_number i).
Proof.
 revert i;induction k;intros i H;dependent elimination i.
 - exfalso;apply H;reflexivity.
 - eexists;split;reflexivity.
 - exists fzero;split;reflexivity.
 - match goal with j:Fin _ |- _=>rename j into i end.
   cbn[fin_number]in H.
   assert(Hneq:fin_number i<>k)by(intro E;apply H;f_equal;exact E).
   destruct(IHk i Hneq)as[j[Hj Hnum]].
   exists(fsucc j);split.
   + change(shift(@push nat k n u i)=var(fsucc j));rewrite Hj;reflexivity.
   + cbn[fin_number];rewrite lower_index_succ by exact Hneq;now rewrite Hnum.
Qed.

Lemma walk_variable_selected k n(i:Fin n) A q qs : fin_number i=k ->
 walk k(var i)(rvar A)(q::qs)=Done q[(A,q)]qs.
Proof. intro H;cbn[walk rvar];rewrite H,Nat.eqb_refl;reflexivity. Qed.
Lemma walk_variable_other k n(i:Fin n) A qs : fin_number i<>k ->
 walk k(var i)(rvar A)qs=Done(rvar A)[]qs.
Proof. intro H;cbn[walk rvar];apply Nat.eqb_neq in H;now rewrite H. Qed.


Definition WalkProperty selected k n (M:Term nat(S(k+n))) (u:Term nat n) :=
 forall d G A qs Ds,infer selected M d=Some(G,A) ->
 Inputs selected u(selected_types k G)qs Ds -> forall suffix,
 exists output H,
 walk k M d(qs++suffix)=Done output(combine(selected_types k G)qs)suffix /\
 infer selected(@subst_at nat k n M u)output=Some(H,A) /\
 splice k G Ds=Some H.

Lemma walk_list_preservation selected k n(v:Term nat(S(k+n)))(u:Term nat n) :
 WalkProperty selected k n v u ->
 forall As ds G qs Ds,infer_args selected v As ds=Some G ->
 Inputs selected u(selected_types k G)qs Ds -> forall suffix,
 exists output H,
 walk_list(walk k v)ds(qs++suffix)=Done output(combine(selected_types k G)qs)suffix /\
 infer_args selected(@subst_at nat k n v u)As output=Some H /\
 splice k G Ds=Some H.
Proof.
 intro Hv;fix IH 1;intros As ds G qs Ds Hsrc Hinputs suffix.
 destruct As as[t|h fields].
 - destruct t;try discriminate.
   destruct ds as[t|h a];[destruct t;try discriminate|discriminate].
   inversion Hsrc;subst G;inversion Hinputs;subst.
   exists rnil,[];repeat split;reflexivity.
 - destruct h as[t|h a];[destruct t;try discriminate|discriminate].
   destruct fields as[t|A As];[discriminate|].
   destruct ds as[t|h fields];[discriminate|].
   destruct h as[t|h a];[destruct t;try discriminate|discriminate].
   destruct fields as[t|q ds];[discriminate|].
   cbn[infer_args check_args]in Hsrc.
   fold(infer_args selected v As ds)in Hsrc.
   destruct(infer selected v q)as[[D T]|]eqn:Hq;[|discriminate].
   destruct(infer_args selected v As ds)as[E|]eqn:Hds;[|discriminate].
   destruct(code_eqb T A)eqn:Htype;[|discriminate].
   apply code_eqb_exact in Htype;subst T;inversion Hsrc;subst G.
   rewrite selected_types_app in Hinputs.
   destruct(inputs_app _ _ _ _ _ _ _ Hinputs)as[xs[ys[Xs[Ys[-> [-> [Hx Hy]]]]]]].
   destruct(Hv q D A xs Xs Hq Hx(ys++suffix))as[q'[D'[Hwalkq[Hinferq Hspliceq]]]].
   destruct(IH As ds E ys Ys Hds Hy suffix)as[ds'[E'[Hwalkds[Hinferds Hspliceds]]]].
   exists(rcons q' ds'),(D'++E');split.
   + rewrite <-app_assoc;cbn[walk_list];rewrite Hwalkq,Hwalkds.
     rewrite selected_types_app,combine_app_exact by exact(proj1(inputs_lengths _ _ _ _ _ _ Hx)).
     reflexivity.
   + split.
     * change(match infer selected(@subst_at nat k n v u)q',infer_args selected(@subst_at nat k n v u)As ds' with
        |Some(D,T),Some E=>if code_eqb T A then Some(D++E)else None|_,_=>None end=Some(D'++E')).
       rewrite Hinferq,Hinferds,code_eqb_refl;reflexivity.
     * apply splice_app;assumption.
Qed.

Theorem walk_subst_at selected : forall k n(M:Term nat(S(k+n)))(u:Term nat n),
 WalkProperty selected k n M u.
Proof.
 fix IH 3;intros k n M u d G A qs Ds Hsrc Hinputs suffix.
 dependent elimination M.
 - destruct d as[t|h a];[destruct t;try discriminate|discriminate].
   cbn[infer]in Hsrc.
   match type of Hsrc with context[Nat.eqb ?r selected]=>destruct(r=?selected)eqn:Hr end;[|discriminate].
   inversion Hsrc;subst G A;inversion Hinputs;subst.
   exists rconst,[];split;[reflexivity|];split;[cbn[subst_at replace infer rconst];now rewrite Hr|reflexivity].
 - discriminate.
 - destruct d as[t|h A0];[discriminate|].
   destruct h as[t|h a];[destruct t;try discriminate|discriminate].
   cbn[infer]in Hsrc;destruct(typeb A0)eqn:Hform;[|discriminate].
   inversion Hsrc;subst G A.
   match goal with i:Fin _ |- _=>rename i into idx end.
   cbn[selected_types]in Hinputs.
   destruct(fin_number idx=?k)eqn:Hidx.
   + apply Nat.eqb_eq in Hidx;inversion Hinputs;subst.
     match goal with Hnil:Inputs _ _ [] _ _ |- _=>inversion Hnil;subst end.
     exists q,(lift_context k D);split.
     * cbn[selected_types];rewrite Hidx,Nat.eqb_refl;cbn[combine List.app].
       apply walk_variable_selected;exact Hidx.
     * split.
       -- unfold subst_at;cbn[replace];rewrite(push_selected k n u idx Hidx).
          eapply lift_term_infer;assumption.
       -- cbn[splice];rewrite Hidx,Nat.eqb_refl;cbn[splice option_map];now rewrite app_nil_r.
   + apply Nat.eqb_neq in Hidx;inversion Hinputs;subst.
     destruct(push_other k n u idx Hidx)as[j[Hpush Hj]].
     exists(rvar A0),[(lower_index k(fin_number idx),A0)];split.
     * cbn[selected_types];assert((fin_number idx=?k)=false)as Hno by(apply Nat.eqb_neq;exact Hidx).
       rewrite Hno;apply walk_variable_other;exact Hidx.
     * split.
       -- unfold subst_at;cbn[replace];rewrite Hpush;cbn[infer rvar];now rewrite Hform,Hj.
       -- cbn[splice];apply Nat.eqb_neq in Hidx;now rewrite Hidx.
 - match type of Hsrc with context[infer selected(lam ?ann ?body)d]=>rename body into bodyterm end.
   destruct d as[t|h db];[discriminate|].
   destruct h as[t|h a];[destruct t;try discriminate|discriminate].
   cbn[infer]in Hsrc.
   match type of Hsrc with context[infer selected ?body db]=>
     destruct(infer selected body db)as[[D B]|]eqn:Hbody end;[|discriminate].
   inversion Hsrc;subst G A.
   rewrite <-selected_types_outer in Hinputs.
   match goal with body:Term nat(S(S(k+n))) |- _=>
    destruct(IH(S k)n body u db D B qs Ds Hbody Hinputs suffix)
      as[out[H[Hwalk[Hinfer Hsplice]]]] end.
   exists(rabs out),(outer H);split.
   + change(map_output rabs(walk(S k)bodyterm db(qs++suffix))=
      Done(rabs out)(combine(selected_types k(outer D))qs)suffix).
     etransitivity;[exact(f_equal(map_output rabs)Hwalk)|].
     cbn[map_output];rewrite selected_types_outer;reflexivity.
   + split.
     * change(match infer selected(@subst_at nat(S k)n bodyterm u)out with
       Some(J,T)=>Some(outer J,arrow(bound J)T)|None=>None end=Some(outer H,arrow(bound D)B)).
       rewrite Hinfer,(splice_bound k D Ds H Hsplice);reflexivity.
     * apply splice_outer;exact Hsplice.
 - match type of Hsrc with context[infer selected(app ?f ?v)d]=>rename f into funterm;rename v into argterm end.
   destruct d as[t|h fields];[discriminate|].
   destruct h as[t|h a];[destruct t;try discriminate|discriminate].
   destruct fields as[t|df ds];[discriminate|].
   cbn[infer]in Hsrc.
   destruct(infer selected funterm df)as[[D T]|]eqn:Hf;[|discriminate].
   destruct T as[t|h fields];[discriminate|].
   destruct h as[t|h a];[destruct t;try discriminate|discriminate].
   destruct fields as[t|As B];[discriminate|].
   fold(infer_args selected argterm As ds)in Hsrc.
   destruct(infer_args selected argterm As ds)as[E|]eqn:Hv;[|discriminate].
   inversion Hsrc;subst G A;rewrite selected_types_app in Hinputs.
   destruct(inputs_app _ _ _ _ _ _ _ Hinputs)as[xs[ys[Xs[Ys[-> [-> [Hx Hy]]]]]]].
   destruct(IH k n funterm u df D(arrow As B)xs Xs Hf Hx(ys++suffix))
     as[df'[D'[Hw[Ht Hs]]]].
   destruct(walk_list_preservation selected k n argterm u(IH k n argterm u)
     As ds E ys Ys Hv Hy suffix)as[ds'[E'[Hw'[Ht' Hs']]]].
   exists(rapp df' ds'),(D'++E');split.
   + rewrite <-app_assoc;change(match walk k funterm df(xs++ys++suffix)with
      Done f' fs rest=>match walk_list(walk k argterm)ds rest with
       Done ds' uses tail=>Done(rapp f' ds')(fs++uses)tail|Failed e=>Failed e end
      |Failed e=>Failed e end=Done(rapp df' ds')(combine(selected_types k(D++E))(xs++ys))suffix).
     rewrite Hw,Hw',selected_types_app,combine_app_exact by exact(proj1(inputs_lengths _ _ _ _ _ _ Hx));reflexivity.
   + split.
     * change(infer selected(app(@subst_at nat k n funterm u)(@subst_at nat k n argterm u))(rapp df' ds')=Some(D'++E',B)).
       rewrite(infer_application selected _ _ _ _ _ _ _ _ Ht),Ht';reflexivity.
     * apply splice_app;assumption.
Qed.

Print Assumptions walk_subst_at.
Print Assumptions inputs_app.
Print Assumptions push_selected.
Print Assumptions push_other.
End ResourceSubstitutionTransform.
