(** Weaken an actual principal variable operand past a younger declaration.
    Both destination lookups are constructed from their old rows. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCallArguments ArithmeticBinaryConstructors ArithmeticIndexBump ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticContextInsertionSyntax.
From ManuscriptErasureShift Require Import Resources Clause.
From ManuscriptSignedShift Require RawBuild.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews HeadFacts GradeInduction.
From ManuscriptPassLabels Require CertificateLabels LabelViews.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptOperandWeakening Require VariableNode Conversion Result Install YoungerLookup.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=TypingProgram.extend.
Definition fields n D E C h A g:=[Succ n;D;E;C;h;A;g;ext D C;ext E h].
Lemma fields_ren n D E C h A g f:map(rn f)(fields n D E C h A g)=
 fields(rn f n)(rn f D)(rn f E)(rn f C)(rn f h)(rn f A)(rn f g).
Proof. unfold fields,ext;cbn[map];rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma local G a V H n D E C h g c i A A' u v
 (F:derives G(funded a))(labs:derives G(CertificateLabels.model V H))(cap:derives G(Le(Workspace.price(a 6))V))
 (rawcap:derives G(Le(Workspace.price(a 6))(a 8)))
 (room:Install.fit G(a 6)(fields n D E C h A' g))(old:derives G(Le(node CVar[c])(a 0)))
 (decl:derives G(fact(a 9)(Succ(a 8))Code[C]))(wf:derives G(VariablePremises.wf(a 10)(a 11)(Succ n)(ext D C)(ext E h)))
 (N:derives G(fact(a 3)(Succ(a 2))Natural[c;i]))(L:derives G(fact(a 3)(Succ(a 2))Lookup[D;i;A]))
 (gr:derives G(lookup(a 0)(a 1)E i g))(la:derives G(graph(a 6)(a 7)Zero A A'))
 (sx:derives G(graph(a 6)(a 7)Zero(var c)u))(lh:derives G(graph(a 6)(a 7)Zero(var c)v)):
 derives G(Result.proof_at V H(a 10)(a 11)(Succ n)(ext D C)(ext E h)(node CVar[c])u v A' g).
Proof.
 pose(number:=old_shift _ _ _ _ F N);pose(iroom:=ShiftFrame.field _ _ _ _ _ 1 number).
 assert(graded:derives G(lookup(a 10)(a 11)(ext E h)(Succ i)g)).
 { eapply YoungerLookup.grade;[exact F| |exact gr].
   repeat match goal with |-Install.fit _ _ (_::_)=>apply Conversion.cons_fit| |-Install.fit _ _ []=>apply Conversion.nil_fit end.
   all:first[exact iroom|apply room;cbn[fields In];tauto]. }
 assert(lookup':derives G(fact(a 9)(Succ(a 8))Lookup[ext D C;Succ i;A'])).
 { eapply(YoungerLookup.classifier G a D C i A A' F rawcap);[|exact decl|exact L|exact la].
   repeat match goal with |-Install.fit _ _ (_::_)=>apply Conversion.cons_fit| |-Install.fit _ _ []=>apply Conversion.nil_fit end.
   all:first[exact iroom|apply room;cbn[fields In];tauto]. }
 eapply(VariableNode.inspect G(a 6)(a 7)Zero c i u v _ (shift_raw _ _ (base _ _ F))number sx lh).
 intros J f m d j es eh num bump;rewrite Result.proof_ren,LabelViews.code_ren;unfold ext;rewrite !ArithmeticBinaryConstructors.binary_rename.
 pose proof(m _ F)as f1;rewrite funded_ren in f1;pose proof(m _ labs)as lm;rewrite Conversion.labels_ren in lm.
 pose proof(m _ cap)as cap1;cbn[rename_formula]in cap1;rewrite Conversion.room_ren in cap1.
 pose proof(m _ old)as ob;cbn[rename_formula]in ob;rewrite LabelViews.code_ren in ob.
 pose proof(Conversion.mapped_fit _ _ _ _ _ m room)as sizes;rewrite fields_ren in sizes.
 pose proof(m _ wf)as w;rewrite VariablePremises.wf_ren in w;unfold ext in w;rewrite !ArithmeticBinaryConstructors.binary_rename in w.
 pose proof(m _ number)as nc;unfold ShiftFrame.raw in nc;rewrite fact_rename in nc.
 pose(idx:=ArithmeticIndexBump.above_value _ _ _ _ (zero _ _) bump).
 apply(VariableNode.written J(mapped(rn f)a)(rn f V)(rn f H)(rn f n)(ext(rn f D)(rn f C))(ext(rn f E)(rn f h))(rn f g)Zero(rn f c)(rn f i)d j(rn f A')(rn f u)(rn f v) f1 lm cap1 ob);
 [|exact nc|exact num|exact bump|exact es|exact eh|exact w| |].
 - intros t occ;apply sizes;cbn[fields In]in *;tauto.
 - pose proof(m _ graded)as gg;unfold lookup in gg;rewrite fact_rename in gg;cbn[map]in gg;unfold ext in gg;rewrite ArithmeticBinaryConstructors.binary_rename in gg.
   eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|apply symmetry,idx|apply eq_reflexivity|exact gg].
 - pose proof(m _ lookup')as ll;rewrite fact_rename in ll;cbn[map]in ll;unfold ext in ll;rewrite ArithmeticBinaryConstructors.binary_rename in ll.
   eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity|apply symmetry,idx|apply eq_reflexivity|exact ll].
Qed.
Theorem from_typed G a V H n D E C h g c A A' u v
 (F:derives G(funded a))(labs:derives G(CertificateLabels.model V H))(cap:derives G(Le(Workspace.price(a 6))V))
 (rawcap:derives G(Le(Workspace.price(a 6))(a 8)))(room:Install.fit G(a 6)(fields n D E C h A' g))
 (decl:derives G(fact(a 9)(Succ(a 8))Code[C]))(wf:derives G(VariablePremises.wf(a 10)(a 11)(Succ n)(ext D C)(ext E h)))
 (src:derives G(typed(a 0)(a 1)n D E(node CVar[c])(var c)A g))
 (la:derives G(graph(a 6)(a 7)Zero A A'))(sx:derives G(graph(a 6)(a 7)Zero(var c)u))
 (lh:derives G(graph(a 6)(a 7)Zero(var c)v)):
 derives G(Result.proof_at V H(a 10)(a 11)(Succ n)(ext D C)(ext E h)(node CVar[c])u v A' g).
Proof.
 pose(ob:=Workspace.field _ _ _ _ _ 3 src).
 eapply(VariablePremises.variable _ _ _ _ _ _ _ _ _ _ _ _ (source_six _ _ (base _ _ F))src).
 intros J f m i _ grade num lk;rewrite Result.proof_ren,LabelViews.code_ren;unfold ext;rewrite !ArithmeticBinaryConstructors.binary_rename.
 pose proof(m _ F)as f1;rewrite funded_ren in f1;pose proof(m _ labs)as lm;rewrite Conversion.labels_ren in lm.
 pose proof(m _ cap)as cap1;pose proof(m _ rawcap)as cap2;cbn[rename_formula]in cap1,cap2;rewrite Conversion.room_ren in cap1,cap2.
 pose proof(Conversion.mapped_fit _ _ _ _ _ m room)as fits;rewrite fields_ren in fits.
 pose proof(m _ ob)as cost;change(derives J(Le(rn f(node CVar[c]))(rn f(a 0))))in cost;rewrite LabelViews.code_ren in cost.
 pose proof(m _ decl)as dc;rewrite fact_rename in dc.
 pose proof(m _ wf)as w;rewrite VariablePremises.wf_ren in w;unfold ext in w;rewrite !ArithmeticBinaryConstructors.binary_rename in w.
 pose proof(m _ la)as type;pose proof(m _ sx)as subj;pose proof(m _ lh)as marks;rewrite graph_ren in type,subj,marks;
 unfold var in subj,marks;rewrite ArithmeticArgumentPruning.unary_rename in subj,marks.
 exact(local J(mapped(rn f)a)_ _ _ _ _ _ _ _ _ i _ _ _ _ f1 lm cap1 cap2 fits cost dc w num lk grade type subj marks).
Qed.
Print Assumptions from_typed.
