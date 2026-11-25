(** Complete the selected sort and de Bruijn zero branches of both
    application rules. For a lambda the tested term is its body. For a
    neutral head it is the dependent codomain. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedSourceTransfer ArithmeticTypedModelSyntax ArithmeticTypedSourceApplicationCases ArithmeticTypedSourceImages ArithmeticTypedSourceProductTyping ArithmeticTypedSourceParallelEntries
 ArithmeticArgumentPruning ArithmeticFactTransport ArithmeticTypedLambdaBody ArithmeticSourceBetaSort ArithmeticSourceBetaSelectedVariable ArithmeticSourceBetaDirectWindow
 ArithmeticTypedSourceReadbackWindow ArithmeticSourceLocations ArithmeticSourceTypedEndpoint ArithmeticSourceApplicationSelection ArithmeticSelectedCodomainLeaves
 ArithmeticSelectedSourceHistories ArithmeticParallelPassBounds ArithmeticTypedSourceParallelContractum ArithmeticTypedSourceLocalSweeps ArithmeticBoundedDigits.
Module ArithmeticSourceApplicationLeafCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation fs:=(nat->term).
Local Abbreviation sort:=(unary TSort).
Local Abbreviation var:=(unary TVar).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation ann:=ArithmeticTypedSourceParallelEntries.annotation.
Local Abbreviation sub:=ArithmeticTypedSourceParallelEntries.subject.
Local Abbreviation data:=ArithmeticTypedSourceApplicationCases.data.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation digitF:=ArithmeticBoundedDigits.digitF.
Local Abbreviation final:=ArithmeticTypedSourceLocalSweeps.final.
Local Abbreviation target:=ArithmeticSourceApplicationSelection.target.
Local Abbreviation basis:=ArithmeticSourceApplicationSelection.basis.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation share:=ArithmeticTypedSourceParallelContractum.shared.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Opaque iterate.
Definition shape variable P t a:=if variable:bool then And (Eq t (var a))(fact (syntax_table P)(Succ(syntax_bound P)) Natural [a;Zero]) else Eq t (sort a).
Theorem from_children G variable P Q (p w:fs) mode v q L K u z a (MP:derives G (conditions P)) (MQ:derives G (conditions Q))
 (I:derives G (inc P Q)) (RW:derives G (Le (normal_bound P) v)) (BS:derives G (Le (iterate 256 v)(syntax_bound Q))) (BN:derives G (Le (iterate 256 v)(normal_bound Q)))
 (D:derives G (data P p mode w)) (S:derives G (shape variable P (sub mode w) a)) (F:derives G (ready v q))
 (H:derives G (seen v q (p 0)(ann mode w)(sub mode w)(w 2)(w 15) u L)) (C:derives G (seen v q (p 0)(ann mode w)(w 11)(w 2)(w 15) z K)):
 derives G (target mode Q p w u z).
Proof.
 pose proof (and_left _ _ _ D) as child;pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ child))) as df.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ child)))) as dx.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ child)))) as types.
 pose proof (ArithmeticTypedSourceImages.typed _ _ _ _ _ _ _ _ _ dx) as tx.
 pose proof (ArithmeticTypedSourceImages.normal_value _ _ _ _ _ _ _ _ _ dx) as nx.
 pose proof (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ F) as fr.
 pose proof (and_right _ _ _ H) as nh;pose proof (and_right _ _ _ C) as nc.
 destruct mode as [k|].
 - destruct variable.
   + eapply (ArithmeticSelectedCodomainLeaves.variable G P Q (share v q) (p 0)(p 1)(w 10)(w 11)(w 2)(w 16) a K (w 15) z);[exact MP|exact I|exact fr|get types|exact tx|exact nx|get S|get S|exact nc].
   + eapply (ArithmeticSelectedCodomainLeaves.sort G P Q (share v q) v (p 0)(p 1)(w 10)(w 11)(w 2)(w 16) a K (w 15) z);[exact MP|exact MQ|exact I|exact fr|exact RW|exact BS|exact BN|get types|exact tx|exact S|exact nc].
 - pose proof (ArithmeticTypedSourceParallelEntries.selected G P p w None MP D) as parts.
   pose proof (ArithmeticTypedLambdaBody.body G (normal_bound P)(syntax_table P)(Succ(syntax_bound P))(normal_table P)(p 0)(p 1)(w 0)(w 1)(w 10)(w 11)
     (normal_model _ _ MP) (and_left _ _ _ parts) (ArithmeticTypedSourceImages.typed _ _ _ _ _ _ _ _ _ df)) as origin.
   destruct variable.
   + eapply (ArithmeticSourceBetaSelectedVariable.reenter G P Q (share v q)(p 0)(p 1)(w 10)(w 11)(w 1)(w 2)(w 14)(w 15)(w 16) a (w 15) L K u z);
     [exact MP|exact I|exact fr|get origin|get types|get types|get types|get types|exact tx|exact nx|get S|get S|exact nh|exact nc].
   + eapply (ArithmeticSourceBetaSort.reenter G P Q (share v q) v (p 0)(p 1)(w 10)(w 11)(w 1)(w 2) a (w 16)(w 15) L K u z);
     [exact MP|exact MQ|exact I|exact fr|exact RW|exact BS|exact BN|exact tx|get origin|get types|exact S|exact nh|exact nc].
Qed.
Theorem application G b e mid stop r d h C p w s mode v q L K u z a variable (B:basis G b e mid stop r d h C p s)
 (D:derives G (data (at_model mid) p mode w)) (V:derives G (digitF (e 6)(e 5)(final mid (w 15)) v))
 (S:derives G (shape variable (at_model mid)(sub mode w) a)) (F:derives G (ready v q))
 (H:derives G (seen v q (p 0)(ann mode w)(sub mode w)(w 2)(w 15) u L)) (Z:derives G (seen v q (p 0)(ann mode w)(w 11)(w 2)(w 15) z K)):
 derives G (target mode (at_model stop) p w u z).
Proof.
 pose proof (ArithmeticSourceApplicationSelection.window _ _ _ _ _ _ _ _ _ _ _ _ _ 1178 ltac:(lia) B D) as win.
 destruct B as [ce seg paid en rest rule raw gr orig].
 pose proof (ArithmeticSourceApplicationSelection.input _ _ _ paid) as mp;pose proof (conditions_at _ _ _ (and_left _ _ _ en)) as mq.
 pose proof (ArithmeticTypedSourceReadbackWindow.costs _ _ _ _ _ _ seg paid en win V) as cc.
 assert (room:derives G (Le (iterate 256 v)(seed stop))) by (eapply transitive;[apply (height_monotone 256 1100);lia|do 2 eapply and_right;exact cc]).
 assert (bs:derives G (Le (iterate 256 v)(syntax_bound (at_model stop)))) by (eapply transitive;[exact room|apply ArithmeticTypedModelSyntax.syntax_cover]).
 assert (bn:derives G (Le (iterate 256 v)(normal_bound (at_model stop)))) by (eapply transitive;[exact room|apply ArithmeticTypedModelSyntax.normal_cover]).
 eapply (from_children G variable (at_model mid)(at_model stop) p w mode v q L K u z a);[exact mp|exact mq| |get cc|exact bs|exact bn|exact D|exact S|exact F|exact H|exact Z].
 apply and_intro;[exact (ArithmeticTypedSourceTransfer.joint _ _ mp)|apply and_intro;[exact (ArithmeticTypedSourceTransfer.joint _ _ mq)|apply and_intro]].
 - eapply transitive;[eapply and_left;exact cc|eapply transitive;[apply increasing|exact bs]].
 - eapply transitive;[eapply and_left;eapply and_right;exact cc|eapply transitive;[apply increasing|exact bn]].
Qed.
End ArithmeticSourceApplicationLeafCases.
Print Assumptions ArithmeticSourceApplicationLeafCases.application.
