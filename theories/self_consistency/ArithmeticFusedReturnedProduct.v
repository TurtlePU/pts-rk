(** The two component grades of a reappearing product survive the actual
    hereditary computation, including the computation below its binder. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFactTransport
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryFunctionality ArithmeticFusedBinderAssembly ArithmeticFusedSpineBinder
 ArithmeticFusedReturnedClassifier ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameActions ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameLeaves
 ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroFrameRules ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameLift ArithmeticFusedZeroStructuralInputs
 ArithmeticFusedZeroStructuralExecution ArithmeticFusedZeroTypedApplication ArithmeticFusedZeroFrameInduction ArithmeticFusedZeroTotality ArithmeticFusedZeroInitialFrame
 ArithmeticHereditaryNormalSyntax ArithmeticTypedSourceProductTyping ArithmeticRelativeModelCarrier ArithmeticNormalizedProgram.
Module ArithmeticFusedReturnedProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves
 ArithmeticFusedZeroFrameWitnesses.ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroStructuralInputs.ArithmeticFusedZeroStructuralInputs
 ArithmeticFusedZeroStructuralExecution.ArithmeticFusedZeroStructuralExecution.
Local Abbreviation sort:=(unary TSort).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation grd:=ArithmeticFusedZeroTypedApplication.grade.
Local Abbreviation rn:=rename_term.
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|assumption|exact tt].
Definition grades Q n D X Z a i b j:=And (And (typing Q n D X (sort a)) (grd Q a i))
 (And (typing Q (Succ n) (ext D X) Z (sort b)) (grd Q b j)).
Lemma grades_ren Q n D X Z a i b j f:rename_formula f (grades Q n D X Z a i b j)=grades (rename_parameters f Q)(rn f n)(rn f D)(rn f X)(rn f Z)(rn f a)(rn f i)(rn f b)(rn f j).
Proof. unfold grades,grd;cbn [rename_formula];rewrite !typing_rename,!ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename,!ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Definition answer F (v p:nat->term) X Z:=Imp (replaced (terminal F) Zero (v 12) (v 14) (pi (p 2) (p 3)) (pi X Z))
 (grades (destination F) (v 12) (v 13) X Z (p 7)(p 8)(p 9)(p 10)).
Lemma answer_ren F v p X Z f:rename_formula f (answer F v p X Z)=answer (rename_family f F)(pmap f v)(pmap f p)(rn f X)(rn f Z).
Proof. unfold answer;cbn [rename_formula];rewrite replaced_rename,!ArithmeticBinaryConstructors.binary_rename,grades_ren;reflexivity. Qed.
Definition child G F v r p z Y NY X Z (C:context G F v r p)
 (bound:forall i,i<13->derives G (Le (z i) (box F)))
 (ch:derives G (binder F v z p Y)) (dom:derives G (annotation_point F v p Y NY)):derives G (answer F v p X Z).
Proof.
 pose (N:=terminal F);pose (Q:=destination F);pose (n:=v 12);pose (D:=v 13);pose (E:=v 14).
 pose proof (fixed C terminal_model) as M.
 pose proof (ArithmeticFusedZeroFrameLift.under G F z (p 0) (p 1) (p 2) n D E Y (p 3) (sort (p 9))
 bound ch (container C) (range _ _ _ _ _ C) (source C RangeIH)) as cr.
 pose proof (ArithmeticFusedZeroFrameRules.target _ F Natural [p 7;p 8] (fixed C) (source C DomainGrade)) as na.
 pose proof (ArithmeticFusedZeroFrameRules.target _ F Natural [p 9;p 10] (fixed C) (source C RangeGrade)) as nb.
 apply imp_intro;match goal with |-derives (?A::?H) _=>pose (J:=A::H);pose (row:=here H A) end.
 pose proof (ArithmeticFusedSpineBinder.children J N false Zero n E (z 12) (p 2)(p 3) X Z
 (under _ _ _ M) (under _ _ _ (and_right _ _ _ ch)) row) as parts.
 pose proof (ArithmeticFusedReturnedClassifier.sorted_point J (classes F) N Q Zero (p 0)(p 1) n D E (p 2)(p 7) X Y NY
 (under _ _ _ M) (under _ _ _ dom) (and_left _ _ _ parts)) as dx.
 pose proof (ArithmeticFusedReturnedClassifier.sorted J (classes F) N Q (width F) Zero (Succ(p 0))(bctx p) (Succ n)(ext D Y) _ (p 3) (p 9) Z
 (under _ _ _ M) (under _ _ _ cr) (and_right _ _ _ parts)) as dz.
 assert (xy:derives J (Eq Y X)) by (eapply (ArithmeticHereditaryFunctionality.replace_unique _ (ArithmeticFusedBinderAssembly.worker N));
 [apply under;exact (ArithmeticFusedBinderAssembly.functional _ _ M)|apply under;eapply and_left;exact dom|eapply and_left;exact parts]).
 assert (ctx:derives J (Eq (ext D Y)(ext D X))) by (apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|exact xy]).
 apply and_intro;apply and_intro;[exact dx|apply under;exact na|eapply ArithmeticFactTransport.transport;[|exact dz];eqs|apply under;exact nb].
Qed.
Theorem product G F v r p X Z (C:context G F v r p):derives G (answer F v p X Z).
Proof.
 eapply (pair G F v (p 0) (p 1) (p 2) (sort (p 7))).
 - exact (ArithmeticFusedZeroFrameActions.use G F v _ _ _ _ (small C) (source C DomainIH) (frame C) (annotation _ _ _ _ _ C)).
 - intros K f m Y NY domain;rewrite answer_ren;rewrite ArithmeticArgumentPruning.unary_rename in domain.
   pose (s:=lifted_context _ _ _ m _ _ _ _ C). pose (P:=pmap f p). pose (V:=pmap f v). pose (F':=rename_family f F).
   assert (dom:derives K (annotation_point F' V P Y NY)) by exact domain.
   pose proof (supply C K f m V (P 0) (P 1) (P 2) Y NY (P 7) (P 8) (bctx P) (P 3) (sort (P 9))
   (frame s) (source s DomainType) (source s RangeType) (annotation _ _ _ _ _ s) (source s DomainGrade) dom) as lift.
   eapply (ArithmeticFusedZeroFrameWitnesses.frame K F' (P 0) (P 1) (P 2) (V 12) (V 13) (V 14) Y);[exact lift|].
   intros J g l z b ch;rewrite answer_ren.
   eapply child;[exact (lifted_context _ _ _ l _ _ _ _ s)|exact b|exact ch|rewrite <-annotation_ren;exact (l _ dom)].
Qed.
Definition fields k C A B a i b j c h (l:nat):=match l with
 |0=>k|1=>C|2=>A|3=>B|7=>a|8=>i|9=>b|10=>j|11=>c|12=>h|_=>Zero end.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Theorem from_source_scoped G O S w (v:nat->term) k C A B c h a i b j X Z
 (F:=ArithmeticFusedZeroFrameProvider.layout O S w) (M:ready G F) (P:ArithmeticFusedZeroFrameProvider.supplied_scoped G O S w)
 (bd:forall l,l<15->derives G (Le (v l) (box F))) (st:derives G (state F v k C))
 (T:derives G (typing O k C (pi A B) (sort c))) (N:derives G (ArithmeticHereditaryNormalSyntax.normal O k (pi A B)))
 (NC:derives G (grd O c h)) (H:derives G (ArithmeticTypedSourceProductTyping.components O k C A B h a i b j))
 (R:derives G (replaced (terminal F) Zero (v 12)(v 14) (pi A B) (pi X Z))):
 derives G (grades (destination F)(v 12)(v 13) X Z a i b j).
Proof.
 pose (p:=fields k C A B a i b j c h);pose (pr:=ArithmeticFusedZeroFrameProvider.construct_scoped G O S w M P).
 assert (cap:derives G (Le (ArithmeticFusedZeroFrameBounds.data F)(box F))) by exact (P ArithmeticFusedZeroFrameProvider.DataBox).
 pose proof (ArithmeticFusedZeroTotality.gate _ F M pr cap) as gate.
 pose proof (ArithmeticFusedZeroInitialFrame.normalized G O S w M k (pi A B) N) as norm.
 assert (ct:context G F v Product p).
 { constructor;[exact M|exact pr|exact cap|exact bd|exact st|].
   intro which;destruct which;cbn [input subject classifier bctx p fields];first [exact T|exact norm|exact NC|get H|apply eq_reflexivity|
   eapply (ArithmeticFusedZeroFrameInduction.at_typing _ F);[exact M|exact gate|get H]]. }
 exact (imp_elim _ _ _ (product _ _ _ _ _ X Z ct) R).
Qed.
Theorem from_source G O S w (v:nat->term) k C A B c h a i b j X Z
 (F:=ArithmeticFusedZeroFrameProvider.layout O S w) (M:ready G F) (P:ArithmeticFusedZeroFrameProvider.supplied G O S w)
 (bd:forall l,l<15->derives G (Le (v l) (box F))) (st:derives G (state F v k C))
 (T:derives G (typing O k C (pi A B) (sort c))) (N:derives G (ArithmeticHereditaryNormalSyntax.normal O k (pi A B)))
 (NC:derives G (grd O c h)) (H:derives G (ArithmeticTypedSourceProductTyping.components O k C A B h a i b j))
 (R:derives G (replaced (terminal F) Zero (v 12)(v 14) (pi A B) (pi X Z))):
 derives G (grades (destination F)(v 12)(v 13) X Z a i b j).
Proof. exact (from_source_scoped G O S w v k C A B c h a i b j X Z M
 (ArithmeticFusedZeroFrameProvider.scope_inputs _ _ _ _ M P) bd st T N NC H R). Qed.
Definition source_lambda k C A B t a i b j l:=match l with 4=>t|_=>fields k C A B a i b j Zero Zero l end.
Theorem from_lambda_family G F (v:nat->term) k C A B t a i b j X Z
 (M:ready G F) (pr:ArithmeticFusedZeroFrameProvider.provider G F)
 (cap:derives G (Le (ArithmeticFusedZeroFrameBounds.data F)(box F)))
 (bd:forall l,l<15->derives G (Le (v l) (box F))) (st:derives G (state F v k C))
 (T:derives G (typing (origin F) k C (binary TLam A t) (pi A B)))
 (N:derives G (ArithmeticHereditaryNormalSyntax.normal (origin F) k (binary TLam A t)))
 (body:derives G (typing (origin F) (Succ k)(ext C A) t B))
 (H:derives G (grades (origin F) k C A B a i b j))
 (R:derives G (replaced (terminal F) Zero (v 12)(v 14) (pi A B) (pi X Z))):
 derives G (grades (destination F)(v 12)(v 13) X Z a i b j).
Proof.
 pose (p:=source_lambda k C A B t a i b j).
 pose proof (ArithmeticFusedZeroTotality.gate _ F M pr cap) as gate.
 assert (norm:derives G (ArithmeticHereditaryNormalSyntax.normal (terminal F) k (binary TLam A t))).
 { eapply (ArithmeticRelativeModelCarrier.two_model_fact _ _ _ _ _ _ _ _ _ ArithmeticNormalizedProgram.Normal [k;binary TLam A t]);
   [exact (M source_normal)|exact (M source_syntax)|exact (original_model _ _ (M origin_model))|exact (original_model _ _ (M terminal_model))|
    exact (normal_model _ _ (M origin_model))|exact (normal_model _ _ (M terminal_model))|exact N]. }
 pose proof (and_left _ _ _ H) as dom0;pose proof (and_right _ _ _ H) as cod0.
 assert (ct:context G F v Abstraction p).
 { constructor;[exact M|exact pr|exact cap|exact bd|exact st|].
   intro which;destruct which;cbn [input subject classifier bctx p source_lambda fields];first [exact T|exact norm|exact body|get dom0|get cod0|apply eq_reflexivity|
   eapply (ArithmeticFusedZeroFrameInduction.at_typing _ F);[exact M|exact gate|first [exact body|get dom0|get cod0]]]. }
 exact (imp_elim _ _ _ (product _ _ _ _ _ X Z ct) R).
Qed.
Theorem from_lambda_scoped G O S w (v:nat->term) k C A B t a i b j X Z
 (F:=ArithmeticFusedZeroFrameProvider.layout O S w) (M:ready G F) (P:ArithmeticFusedZeroFrameProvider.supplied_scoped G O S w)
 (bd:forall l,l<15->derives G (Le (v l) (box F))) (st:derives G (state F v k C))
 (T:derives G (typing O k C (binary TLam A t) (pi A B)))
 (N:derives G (ArithmeticHereditaryNormalSyntax.normal O k (binary TLam A t)))
 (body:derives G (typing O (Succ k)(ext C A) t B))
 (H:derives G (grades O k C A B a i b j))
 (R:derives G (replaced (terminal F) Zero (v 12)(v 14) (pi A B) (pi X Z))):
 derives G (grades (destination F)(v 12)(v 13) X Z a i b j).
Proof. exact (from_lambda_family G F v k C A B t a i b j X Z M
 (ArithmeticFusedZeroFrameProvider.construct_scoped G O S w M P) (P ArithmeticFusedZeroFrameProvider.DataBox) bd st T N body H R). Qed.
Theorem from_lambda G O S w (v:nat->term) k C A B t a i b j X Z
 (F:=ArithmeticFusedZeroFrameProvider.layout O S w) (M:ready G F) (P:ArithmeticFusedZeroFrameProvider.supplied G O S w)
 (bd:forall l,l<15->derives G (Le (v l) (box F))) (st:derives G (state F v k C))
 (T:derives G (typing O k C (binary TLam A t) (pi A B)))
 (N:derives G (ArithmeticHereditaryNormalSyntax.normal O k (binary TLam A t)))
 (body:derives G (typing O (Succ k)(ext C A) t B))
 (H:derives G (grades O k C A B a i b j))
 (R:derives G (replaced (terminal F) Zero (v 12)(v 14) (pi A B) (pi X Z))):
 derives G (grades (destination F)(v 12)(v 13) X Z a i b j).
Proof. exact (from_lambda_scoped G O S w v k C A B t a i b j X Z M
 (ArithmeticFusedZeroFrameProvider.scope_inputs _ _ _ _ M P) bd st T N body H R). Qed.
End ArithmeticFusedReturnedProduct.
Print Assumptions ArithmeticFusedReturnedProduct.product.
Print Assumptions ArithmeticFusedReturnedProduct.from_source.
Print Assumptions ArithmeticFusedReturnedProduct.from_lambda.

Print Assumptions ArithmeticFusedReturnedProduct.from_source_scoped.
Print Assumptions ArithmeticFusedReturnedProduct.from_lambda_scoped.

Print Assumptions ArithmeticFusedReturnedProduct.from_lambda_family.
