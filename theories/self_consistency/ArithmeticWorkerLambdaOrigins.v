(** A returned lambda inherits its exact domain and body grades from the
    callee body or the argument of this very contraction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticRankedSubstitutionSupply
 ArithmeticSourceModelWitnesses ArithmeticStampCopyViews ArithmeticStampCopySupply ArithmeticGuardedContractumAmbient ArithmeticCopiedLambdaOrigin ArithmeticWorkerLambdaInterface ArithmeticLambdaProfile
 ArithmeticUniformStampObservers ArithmeticUniformLambdaView ArithmeticOffsetSubstitutionSetup ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticWorkerLambdaOrigins.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term.
Local Abbreviation fs:=(nat->term).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation var:=(unary TVar).
Local Abbreviation check:=ArithmeticCheckerFacts.fact.
Local Abbreviation mods:=ArithmeticUniformStampObservers.models.
Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation view:=ArithmeticUniformLambdaView.parts.
Local Abbreviation has:=ArithmeticLambdaProfile.has.
Local Abbreviation fam:=ArithmeticRankedSubstitutionSupply.source.
Local Abbreviation graph:=ArithmeticStampCopySupply.copy_graph.
Local Abbreviation copy:=ArithmeticGuardedContractumAmbient.copy.
Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Definition live p (s:fs):=And (mods p)(And (row p (s 28)(s 29)(s 30)(s 31)(s 32)(s 33))(row p (s 27)(s 26)(s 17)(s 11)(s 10)(s 12))).
Definition answer p (s:fs) i j:=Or (has p (s 28)(s 29)(s 30)(s 31)(s 32) i j)(has p (s 27)(s 26)(s 17)(s 11)(s 10) i j).
Lemma live_ren p s f:rename_formula f (live p s)=live (ren f p)(ren f s).
Proof. unfold live;cbn [rename_formula];rewrite ArithmeticUniformStampObservers.models_ren,!ArithmeticUniformStampObservers.row_ren;reflexivity. Qed.
Lemma answer_ren p s i j f:rename_formula f (answer p s i j)=answer (ren f p)(ren f s)(rn f i)(rn f j).
Proof. unfold answer;cbn [rename_formula];rewrite !ArithmeticLambdaProfile.has_ren;reflexivity. Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Local Ltac move_shape mv E:=let z:=fresh in pose proof (mv _ E) as z;cbn [rename_formula] in z;rewrite binary_rename in z;exact z.
Definition retained G p s P C A t B u l v al bl ag bg dom ah bh
 (F:fam G s P)(M:derives G (live p s))(CM:derives G (graph s C))(H:derives G (copy s C l))(E:derives G (Eq (s 30)(lam A t)))(D:derives G (Eq (s 36)(lam B u)))
 (V:derives G (view p (s 9)(s 35) B u l v al bl ag bg dom ah bh)):derives G (has p (s 28)(s 29)(s 30)(s 31)(s 32) dom bg).
Proof.
 assert (old:derives G (row p (s 28)(s 29)(lam A t)(s 31)(s 32)(s 33))) by (eapply ArithmeticUniformLambdaView.move;[apply eq_reflexivity|apply eq_reflexivity|exact E|get M]).
 eapply (ArithmeticUniformLambdaView.observe G p (s 28)(s 29) A t (s 31)(s 32)(s 33));[get M|exact old|].
 intros J f a b x y c h z mv data;rewrite ArithmeticLambdaProfile.has_ren.
 pose proof (mv _ M) as mm;rewrite live_ren in mm;pose proof (mv _ V) as vv;rewrite ArithmeticUniformLambdaView.parts_ren in vv.
 assert (same:derives J (And (Eq c (rn f dom))(Eq y (rn f bg)))).
 { eapply (ArithmeticWorkerLambdaInterface.compare J (ren f s)(rp f P)(rn f C)(ren f p));[exact (ArithmeticRankedSubstitutionSupply.lift _ _ _ _ _ mv F)|get mm|
 pose proof (mv _ CM) as c0;rewrite ArithmeticStampCopySupply.graph_rename in c0;exact c0|pose proof (mv _ H) as a0;rewrite ArithmeticGuardedContractumAmbient.copy_ren in a0;exact a0|
 move_shape mv E|move_shape mv D|exact data|exact vv]. }
 eapply ArithmeticLambdaProfile.pack;[exact data|move_shape mv E|eapply and_left;exact same|eapply and_right;exact same].
Qed.
Definition selected_label G s C l name
 (RM:derives G (ArithmeticCheckerFacts.model (s 13)(s 14)(Succ(s 13))))(CM:derives G (graph s C))(H:derives G (copy s C l))
 (E:derives G (Eq (s 30)(var name)))(N:derives G (check (s 14)(Succ(s 13)) Natural [name;s 34])):derives G (Eq (s 11) l).
Proof.
eapply (ArithmeticStampCopyViews.selected_variable G (ArithmeticStampCopySupply.copy_cap s) C (s 13)(s 14)(s 13)(s 14)(s 11)(s 34) name (s 31) l);
 [exact RM|exact RM|exact CM| |exact N]. eapply ArithmeticFactTransport.transport;[|exact H];repeat first [split|exact tt|apply eq_reflexivity|exact E].
Qed.
Definition argument G p s C B u l v al bl ag bg dom ah bh name
 (M:derives G (live p s))(RM:derives G (ArithmeticCheckerFacts.model (s 13)(s 14)(Succ(s 13))))(CM:derives G (graph s C))(H:derives G (copy s C l))
 (E:derives G (Eq (s 30)(var name)))(D:derives G (Eq (s 17)(lam B u)))(N:derives G (check (s 14)(Succ(s 13)) Natural [name;s 34]))
 (V:derives G (view p (s 9)(s 35) B u l v al bl ag bg dom ah bh)):derives G (has p (s 27)(s 26)(s 17)(s 11)(s 10) dom bg).
Proof.
 pose proof (selected_label _ _ _ _ _ RM CM H E N) as L.
 assert (old:derives G (row p (s 27)(s 26)(lam B u)(s 11)(s 10)(s 12))) by (eapply ArithmeticUniformLambdaView.move;[apply eq_reflexivity|apply eq_reflexivity|exact D|get M]).
 eapply (ArithmeticUniformLambdaView.observe G p (s 27)(s 26) B u (s 11)(s 10)(s 12));[get M|exact old|].
 intros J f a b x y c h z mv data;rewrite ArithmeticLambdaProfile.has_ren.
 pose proof (mv _ M) as mm;rewrite live_ren in mm;pose proof (mv _ V) as vv;rewrite ArithmeticUniformLambdaView.parts_ren in vv.
 pose proof (ArithmeticLambdaProfile.compare _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ mm)(and_left _ _ _ mm) data vv (mv _ L)) as same.
 eapply ArithmeticLambdaProfile.pack;[exact data|move_shape mv D|eapply and_left;exact same|eapply and_right;exact same].
Qed.
Theorem cases G p s P C B u l v al bl ag bg dom ah bh
 (F:fam G s P)(M:derives G (live p s))(CM:derives G (graph s C))(H:derives G (copy s C l))(D:derives G (Eq (s 36)(lam B u)))
 (V:derives G (view p (s 9)(s 35) B u l v al bl ag bg dom ah bh))
 (X:formula)
 (keep:forall J f A t,ArithmeticSourceModelWitnesses.extends G J f->
   derives J (Eq (rn f (s 30))(lam A t))->
   derives J (rename_formula f (has p (s 28)(s 29)(s 30)(s 31)(s 32) dom bg))->derives J (rename_formula f X))
 (take_arg:forall J f name,ArithmeticSourceModelWitnesses.extends G J f->
   derives J (Eq (rn f (s 30))(var name))->derives J (check (rn f (s 14))(Succ(rn f (s 13))) Natural [name;rn f (s 34)])->
   derives J (Eq (rn f (s 17)) (rn f (s 36)))->derives J (Eq (rn f (s 11))(rn f l))->
   derives J (rename_formula f (has p (s 27)(s 26)(s 17)(s 11)(s 10) dom bg))->derives J (rename_formula f X)):derives G X.
Proof.
 pose proof (ArithmeticRankedSubstitutionSupply.raw_model _ _ _ F) as rm.
 eapply (ArithmeticCopiedLambdaOrigin.observe G s (s 28)(s 29)(s 30)(s 31)(s 32)(s 33)(s 13)(s 14)(s 34)(s 17) B u).
 - exact (ArithmeticRankedSubstitutionSupply.body_model _ _ _ F).
 - exact (ArithmeticRankedSubstitutionSupply.body_stamp _ _ _ F).
 - exact rm.
 - eapply ArithmeticFactTransport.transport;[|exact (ArithmeticRankedSubstitutionSupply.operation _ _ _ F)];repeat first [split|exact tt|apply eq_reflexivity|exact D].
 - intros J f A t mv eq;eapply (keep J f A t mv eq);rewrite ArithmeticLambdaProfile.has_ren.
   eapply (retained J (ren f p)(ren f s)(rp f P)(rn f C) A t (rn f B)(rn f u)(rn f l)(rn f v));
   [exact (ArithmeticRankedSubstitutionSupply.lift _ _ _ _ _ mv F)|pose proof (mv _ M) as b;rewrite live_ren in b;exact b|
   pose proof (mv _ CM) as b;rewrite ArithmeticStampCopySupply.graph_rename in b;exact b|pose proof (mv _ H) as b;rewrite ArithmeticGuardedContractumAmbient.copy_ren in b;exact b|exact eq|move_shape mv D|
   pose proof (mv _ V) as b;rewrite ArithmeticUniformLambdaView.parts_ren in b;exact b].
 - intros J f name mv eq num dest.
   pose proof (mv _ rm) as raw0;rewrite ArithmeticCheckerFacts.model_rename in raw0.
   pose proof (mv _ CM) as graph0;rewrite ArithmeticStampCopySupply.graph_rename in graph0.
   pose proof (mv _ H) as copy0;rewrite ArithmeticGuardedContractumAmbient.copy_ren in copy0.
   eapply (take_arg J f name mv eq num).
   + eapply transitivity;[exact dest|apply symmetry;move_shape mv D].
   + exact (selected_label J (ren f s) (rn f C) (rn f l) name raw0 graph0 copy0 eq num).
   + rewrite ArithmeticLambdaProfile.has_ren.
   eapply (argument J (ren f p)(ren f s)(rn f C)(rn f B)(rn f u)(rn f l)(rn f v));[pose proof (mv _ M) as b;rewrite live_ren in b;exact b|
   pose proof (mv _ rm) as b;rewrite ArithmeticCheckerFacts.model_rename in b;exact b|
   pose proof (mv _ CM) as b;rewrite ArithmeticStampCopySupply.graph_rename in b;exact b|pose proof (mv _ H) as b;rewrite ArithmeticGuardedContractumAmbient.copy_ren in b;exact b|exact eq|exact dest|exact num|
   pose proof (mv _ V) as b;rewrite ArithmeticUniformLambdaView.parts_ren in b;exact b].
Qed.
Theorem trace G p s P C B u l v al bl ag bg dom ah bh
 (F:fam G s P)(M:derives G (live p s))(CM:derives G (graph s C))(H:derives G (copy s C l))(D:derives G (Eq (s 36)(lam B u)))
 (V:derives G (view p (s 9)(s 35) B u l v al bl ag bg dom ah bh)):derives G (answer p s dom bg).
Proof.
 eapply (cases G p s P C B u l v al bl ag bg dom ah bh F M CM H D V).
 - intros J f A t mv eq h;rewrite answer_ren;apply or_left;rewrite ArithmeticLambdaProfile.has_ren in h;exact h.
 - intros J f name mv eq num raw_eq label_eq h;rewrite answer_ren;apply or_right;rewrite ArithmeticLambdaProfile.has_ren in h;exact h.
Qed.
End ArithmeticWorkerLambdaOrigins.
Print Assumptions ArithmeticWorkerLambdaOrigins.cases.
Print Assumptions ArithmeticWorkerLambdaOrigins.trace.
