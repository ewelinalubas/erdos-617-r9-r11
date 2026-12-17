import R9PackingCheckCore
namespace EG617R9Work
set_option maxHeartbeats 0
set_option maxRecDepth 35000
set_option cbv.warning false
set_option cbv.maxSteps 3000000
theorem certifiedPackingRow0 : (List.range 83).all (fun n=>(List.range (fastD9 0 n)).all (recCell9 0 n))=true := by decide_cbv
end EG617R9Work
