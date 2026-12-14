(** The guarded whole-source application writer. Both recursive calls are
    made on the physical original child slots at their actual typing digits. *)
From ManuscriptFinalApplication Require Ports Exposure Parts Head Join.
From ManuscriptFinalChildStrong Require Carry.
From ManuscriptFinalWalk Require Main.
From ManuscriptWholePair Require Walk Schema Request.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.
Local Abbreviation rn:=rename_term.
Local Abbreviation app:=SubjectTags.application_case.
Section AtNode.
Context {G e c v a b}(world:Schema.world G e)(asked:derives G(Request.inputs(Schema.trace e)(e 1)c v))
 (site:Walk.site G e c v app a b).
Variables cp F r cq T g:term.
Context (fn:Ports.port G e v a b true cp F r)(arg:Ports.port G e v a b false cq T g).
Lemma at_domain w A la (rows:Parts.data G e a b w)(left:Head.leaf G e a w false A la):derives G(Request.result v).
Proof.
 eapply(Head.take _ _ _ _ _ true _ world rows);intros J f m B lb right.
 pose proof(m _ asked)as req;rewrite Schema.inputs_ren in req;rewrite Schema.result_ren.
 exact(Join.write _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
   (Schema.move _ _ _ _ m world)req(Carry.site _ _ _ _ _ _ _ _ _ m site)
   (Parts.moved _ _ _ _ _ _ _ m rows)(Head.move _ _ _ _ _ _ _ _ _ m left)right
   (Ports.move _ _ _ _ _ _ _ _ _ _ _ m fn)(Ports.move _ _ _ _ _ _ _ _ _ _ _ m arg)).
Qed.
End AtNode.

Section AtNode.
Context {G e c v a b}(world:Schema.world G e)(asked:derives G(Request.inputs(Schema.trace e)(e 1)c v))
 (site:Walk.site G e c v app a b).
Variables cp F r cq T g:term.
Context (fn:Ports.port G e v a b true cp F r)(arg:Ports.port G e v a b false cq T g).
Lemma at_product w(rows:Parts.data G e a b w):derives G(Request.result v).
Proof.
 eapply(Head.take _ _ _ _ _ false _ world rows);intros J f m A la left.
 pose proof(m _ asked)as req;rewrite Schema.inputs_ren in req;rewrite Schema.result_ren.
 exact(at_domain(Schema.move _ _ _ _ m world)req(Carry.site _ _ _ _ _ _ _ _ _ m site)
  _ _ _ _ _ _ (Ports.move _ _ _ _ _ _ _ _ _ _ _ m fn)(Ports.move _ _ _ _ _ _ _ _ _ _ _ m arg)
  _ A la(Parts.moved _ _ _ _ _ _ _ m rows)left).
Qed.
End AtNode.

Section AtNode.
Context {G e c v a b}(world:Schema.world G e)(asked:derives G(Request.inputs(Schema.trace e)(e 1)c v))
 (site:Walk.site G e c v app a b).
Variables cp F r cq T g:term.
Context (fn:Ports.port G e v a b true cp F r)(arg:Ports.port G e v a b false cq T g).
Theorem from_ports:derives G(Request.result v).
Proof.
 eapply(Exposure.from_node world asked site);intros J f m w rows.
 pose proof(m _ asked)as req;rewrite Schema.inputs_ren in req;rewrite Schema.result_ren.
 exact(at_product(Schema.move _ _ _ _ m world)req(Carry.site _ _ _ _ _ _ _ _ _ m site)
  _ _ _ _ _ _ (Ports.move _ _ _ _ _ _ _ _ _ _ _ m fn)(Ports.move _ _ _ _ _ _ _ _ _ _ _ m arg)w rows).
Qed.
End AtNode.

Theorem write : Main.writer app.
Proof.
 intros G e c v a b world asked site guard calls.
 eapply(Ports.one world asked site guard calls true);intros J f m cp F r fn.
 pose proof(m _ asked)as req;rewrite Schema.inputs_ren in req;rewrite Schema.result_ren.
 pose(env:=Schema.move _ _ _ _ m world). pose(node:=Carry.site _ _ _ _ _ _ _ _ _ m site).
 eapply(Ports.one env req node (Main.move _ _ _ _ _ m guard)(Carry.children _ _ _ _ _ _ _ m calls) false).
 intros I g mg cq T j arg. pose proof(mg _ req)as query;rewrite Schema.inputs_ren in query;rewrite Schema.result_ren.
 exact(from_ports(Schema.move _ _ _ _ mg env)query(Carry.site _ _ _ _ _ _ _ _ _ mg node)
  _ _ _ _ _ _ (Ports.move _ _ _ _ _ _ _ _ _ _ _ mg fn)arg).
Qed.
Check (write : Main.writer SubjectTags.application_case).
Print Assumptions write.
